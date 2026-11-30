/-
  Starter.Vesting: a linear lamport-vesting vault for Solana, written in Lean 4
  and compiled to sBPF bytecode with lean-svm.

  Someone locks `total` lamports for a beneficiary. Starting at slot `start`,
  they unlock linearly over `duration` slots. The beneficiary can withdraw what
  has unlocked so far, and nothing more.

  Vesting account layout (72 bytes, owned by this program):
    [0..8)    status      : u64     0 = empty, 1 = active
    [8..40)   beneficiary : Pubkey
    [40..48)  total       : u64     lamports being vested
    [48..56)  start       : u64     slot when vesting starts
    [56..64)  duration    : u64     slots until fully vested, 1 ..= 2^32
    [64..72)  withdrawn   : u64     lamports already paid out

  Instructions (first byte of instruction data is the opcode):
    0 Initialize   data: total u64, start u64, duration u64
                   accounts: [0] vesting (signer, writable)  [1] beneficiary
    1 Withdraw     data: amount u64
                   accounts: [0] beneficiary (signer, writable)  [1] vesting (writable)
                             [2] Clock sysvar (SysvarC1ock11111111111111111111111111111111)

  The file has three parts:
    1. the math: a spec in exact arithmetic, the 64-bit version the chain runs, and a proof
       that they agree;
    2. the program;
    3. theorems about the program's actual handlers: who can withdraw, how much, and what
       moves.
-/
import LeanSVM

open LeanSVM

namespace Starter.Vesting

/-! ## Constants -/

abbrev vStatus      : UInt64 := 0
abbrev vBeneficiary : UInt64 := 8
abbrev vTotal       : UInt64 := 40
abbrev vStart       : UInt64 := 48
abbrev vDuration    : UInt64 := 56
abbrev vWithdrawn   : UInt64 := 64
abbrev vSize        : UInt64 := 72

abbrev statusActive : UInt64 := 1

/-- Longest schedule allowed: 2^32 slots (about 54 years). This bound keeps the 64-bit
    math below from overflowing. -/
abbrev maxDuration : UInt64 := 0x100000000

/-- Custom error 1: the withdrawal would take more than has vested so far. -/
abbrev errNotVested : UInt64 := 1

/-- The Clock sysvar address `SysvarC1ock11111111111111111111111111111111`, as four
    little-endian u64 words. -/
abbrev clockKey0 : UInt64 := 0xc974c71817d5a706
abbrev clockKey1 : UInt64 := 0xb65e1d6998635628
abbrev clockKey2 : UInt64 := 0x5c6d4b9ba3b85e8b
abbrev clockKey3 : UInt64 := 0x00000000215b5573

/-! ## 1. The math -/

/-- **Spec.** Lamports vested at slot `now`, in exact (unbounded) arithmetic. -/
def vestedSpec (total start duration now : Nat) : Nat :=
  if now ≤ start then 0
  else if duration ≤ now - start then total
  else total * (now - start) / duration

/-- **Implementation.** The same quantity in 64-bit arithmetic, as it runs on-chain.
    `total * elapsed` can overflow 64 bits, so it uses the identity
    `t*e/d = (t/d)*e + ((t%d)*e)/d`, where every product stays below 2^64 as long as
    `duration ≤ 2^32`. -/
@[inline] def vestedImpl (total start duration now : UInt64) : UInt64 :=
  if now ≤ start then 0
  else
    let elapsed := now - start
    if duration ≤ elapsed then total
    else (total / duration) * elapsed + ((total % duration) * elapsed) / duration

/-- Nothing vests before `start`. -/
theorem vestedSpec_before_start (total start duration now : Nat) (h : now ≤ start) :
    vestedSpec total start duration now = 0 := by
  simp [vestedSpec, h]

/-- Everything has vested once `duration` slots have passed. -/
theorem vestedSpec_after_end (total start duration now : Nat)
    (hd : 0 < duration) (h : start + duration ≤ now) :
    vestedSpec total start duration now = total := by
  unfold vestedSpec
  split
  · exfalso; omega
  · split
    · rfl
    · exfalso; omega

/-- Never more than `total` vests. -/
theorem vestedSpec_le_total (total start duration now : Nat) :
    vestedSpec total start duration now ≤ total := by
  unfold vestedSpec
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.le_refl _
    · apply Nat.div_le_of_le_mul
      have : total * (now - start) ≤ total * duration := Nat.mul_le_mul_left _ (by omega)
      simpa [Nat.mul_comm] using this

/-- Vesting only goes up: a later slot never has less vested. -/
theorem vestedSpec_monotone (total start duration t₁ t₂ : Nat) (h : t₁ ≤ t₂) :
    vestedSpec total start duration t₁ ≤ vestedSpec total start duration t₂ := by
  have hle₁ := vestedSpec_le_total total start duration t₁
  unfold vestedSpec at hle₁ ⊢
  by_cases h₁ : t₁ ≤ start
  · simp [h₁]
  · have h₂ : ¬ t₂ ≤ start := by omega
    simp only [h₁, h₂, ↓reduceIte] at hle₁ ⊢
    by_cases e₂ : duration ≤ t₂ - start
    · simp only [e₂, ↓reduceIte]; exact hle₁
    · have e₁ : ¬ duration ≤ t₁ - start := by omega
      simp only [e₁, e₂, ↓reduceIte]
      exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))

/-- **The on-chain math is exactly the spec.** For any 64-bit inputs with
    `duration ≤ 2^32`, `vestedImpl` returns precisely `vestedSpec`: no overflow and no
    rounding drift. -/
theorem vestedImpl_eq_spec (total start duration now : UInt64) (hd : duration ≤ maxDuration) :
    (vestedImpl total start duration now).toNat =
      vestedSpec total.toNat start.toNat duration.toNat now.toNat := by
  have hdN : duration.toNat ≤ 2 ^ 32 := by
    have h1 := UInt64.le_iff_toNat_le.mp hd
    have h2 : maxDuration.toNat = 2 ^ 32 := rfl
    omega
  have htN : total.toNat < 2 ^ 64 := UInt64.toNat_lt _
  unfold vestedImpl vestedSpec
  by_cases h₁ : now ≤ start
  · have : now.toNat ≤ start.toNat := UInt64.le_iff_toNat_le.mp h₁
    simp [h₁, this]
  · have h₁' : ¬ now.toNat ≤ start.toNat := fun h => h₁ (UInt64.le_iff_toNat_le.mpr h)
    have hsub : (now - start).toNat = now.toNat - start.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt (UInt64.lt_iff_toNat_lt.mpr (by omega)))
    simp only [h₁, h₁', ↓reduceIte]
    by_cases h₂ : duration ≤ now - start
    · have : duration.toNat ≤ now.toNat - start.toNat := by
        rw [← hsub]; exact UInt64.le_iff_toNat_le.mp h₂
      simp [h₂, this]
    · have h₂' : ¬ duration.toNat ≤ now.toNat - start.toNat := by
        rw [← hsub]; exact fun h => h₂ (UInt64.le_iff_toNat_le.mpr h)
      simp only [h₂, h₂', ↓reduceIte]
      -- Name the pieces: t = total, d = duration, e = elapsed.
      generalize ht : total.toNat = t at *
      generalize hdd : duration.toNat = d at *
      have he : (now - start).toNat = now.toNat - start.toNat := hsub
      generalize hee : now.toNat - start.toNat = e at *
      have hepos : 0 < e := by omega
      have hed : e < d := by omega
      have hdpos : 0 < d := by omega
      -- Every intermediate value fits in 64 bits.
      have hq : (total / duration).toNat = t / d := by
        rw [UInt64.toNat_div, ht, hdd]
      have hr : (total % duration).toNat = t % d := by
        rw [UInt64.toNat_mod, ht, hdd]
      have hqe_le : t / d * e ≤ t := by
        calc t / d * e ≤ t / d * d := Nat.mul_le_mul_left _ (Nat.le_of_lt hed)
          _ ≤ t := Nat.div_mul_le_self t d
      have hqe : ((total / duration) * (now - start)).toNat = t / d * e := by
        rw [UInt64.toNat_mul, hq, he]
        exact Nat.mod_eq_of_lt (by omega)
      have hrm : t % d < d := Nat.mod_lt _ hdpos
      have hre_lt : t % d * e < 2 ^ 64 := by
        have h1 : t % d * e < d * d := Nat.mul_lt_mul_of_lt_of_le hrm (Nat.le_of_lt hed) hdpos
        have h2 : d * d ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul hdN hdN
        omega
      have hre : ((total % duration) * (now - start)).toNat = t % d * e := by
        rw [UInt64.toNat_mul, hr, he]
        exact Nat.mod_eq_of_lt hre_lt
      have hrd : (((total % duration) * (now - start)) / duration).toNat = t % d * e / d := by
        rw [UInt64.toNat_div, hre, hdd]
      -- The identity t*e/d = (t/d)*e + ((t%d)*e)/d.
      have hid : t * e / d = t / d * e + t % d * e / d := by
        have hsplit : t * e = d * (t / d * e) + t % d * e := by
          have := Nat.div_add_mod t d
          calc t * e = (d * (t / d) + t % d) * e := by rw [this]
            _ = d * (t / d * e) + t % d * e := by rw [Nat.add_mul, Nat.mul_assoc]
        rw [hsplit, Nat.mul_add_div hdpos]
      have hsum_le : t / d * e + t % d * e / d ≤ t := by
        rw [← hid]
        apply Nat.div_le_of_le_mul
        have : t * e ≤ t * d := Nat.mul_le_mul_left _ (Nat.le_of_lt hed)
        simpa [Nat.mul_comm] using this
      rw [UInt64.toNat_add, hqe, hrd, hid]
      exact Nat.mod_eq_of_lt (by omega)

/-! ## 2. The program -/

/-- Is `acc` the real Clock sysvar? Compares its 32-byte address word by word. -/
@[inline] def isClockSysvar (acc : AccountView) : SolanaM Bool := do
  let k0 ← rawLoadU64 (AccountView.keyPtr acc)
  let k1 ← rawLoadU64 (AccountView.keyPtr acc + 8)
  let k2 ← rawLoadU64 (AccountView.keyPtr acc + 16)
  let k3 ← rawLoadU64 (AccountView.keyPtr acc + 24)
  return k0 == clockKey0 && k1 == clockKey1 && k2 == clockKey2 && k3 == clockKey3

/-- `0 Initialize`: write the schedule into a fresh, program-owned vesting account. -/
@[noinline] def initVault (vesting beneficiary : AccountView) (progId ixPtr : Ptr)
    (ixLen : UInt64) : SolanaM Unit := do
  -- Only whoever holds the vesting account's key can set it up.
  SolanaM.require (← AccountView.isSigner vesting) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable vesting) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vesting) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vesting) == vSize) Err.invalidAccountData
  -- Never overwrite a live schedule.
  SolanaM.require ((← AccountView.readDataU64 vesting vStatus) == 0) Err.accountAlreadyInitialized
  SolanaM.require (ixLen >= 25) Err.invalidInstructionData
  let total    ← loadU64 ixPtr 1
  let start    ← loadU64 ixPtr 9
  let duration ← loadU64 ixPtr 17
  SolanaM.require (duration != 0 && duration <= maxDuration) Err.invalidArgument
  -- The account must already hold the lamports it promises.
  SolanaM.require (total <= (← AccountView.lamports vesting)) Err.insufficientFunds
  AccountView.writeDataU64 vesting vStatus statusActive
  pubkeyCopy (AccountView.dataPtr vesting + vBeneficiary) (AccountView.keyPtr beneficiary)
  AccountView.writeDataU64 vesting vTotal total
  AccountView.writeDataU64 vesting vStart start
  AccountView.writeDataU64 vesting vDuration duration
  AccountView.writeDataU64 vesting vWithdrawn 0

/-- `1 Withdraw`: pay the beneficiary up to what has vested. Every check runs before any
    memory write, so a rejected withdrawal changes nothing. -/
@[noinline] def withdraw (beneficiary vesting clock : AccountView) (progId ixPtr : Ptr)
    (ixLen : UInt64) : SolanaM Unit := do
  -- Who: the beneficiary, and they must sign.
  SolanaM.require (← AccountView.isSigner beneficiary) Err.missingRequiredSignature
  -- Which vault: ours, the right size, active, and naming this beneficiary.
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vesting) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vesting) == vSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 vesting vStatus) == statusActive)
    Err.uninitializedAccount
  SolanaM.require
    (← pubkeyEq (AccountView.dataPtr vesting + vBeneficiary) (AccountView.keyPtr beneficiary))
    Err.illegalOwner
  SolanaM.require (← AccountView.isWritable vesting) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable beneficiary) Err.invalidAccountData
  -- When: the slot must come from the real Clock sysvar, not an account the caller made up.
  SolanaM.require (← isClockSysvar clock) Err.unsupportedSysvar
  let now ← AccountView.readDataU64 clock 0
  -- How much.
  SolanaM.require (ixLen >= 9) Err.invalidInstructionData
  let amount    ← loadU64 ixPtr 1
  let total     ← AccountView.readDataU64 vesting vTotal
  let start     ← AccountView.readDataU64 vesting vStart
  let duration  ← AccountView.readDataU64 vesting vDuration
  let withdrawn ← AccountView.readDataU64 vesting vWithdrawn
  SolanaM.require (duration <= maxDuration) Err.invalidAccountData
  let newWithdrawn := withdrawn + amount
  SolanaM.require (newWithdrawn >= withdrawn) Err.arithmeticOverflow
  SolanaM.require (newWithdrawn <= vestedImpl total start duration now) errNotVested
  -- Effects, only after every check has passed.
  let vLam ← AccountView.lamports vesting
  SolanaM.require (vLam >= amount) Err.insufficientFunds
  let bLam ← AccountView.lamports beneficiary
  SolanaM.require (bLam + amount >= bLam) Err.arithmeticOverflow
  AccountView.setLamports vesting (vLam - amount)
  AccountView.setLamports beneficiary (bLam + amount)
  AccountView.writeDataU64 vesting vWithdrawn newWithdrawn

/-- Program entrypoint: parse the accounts, then dispatch on the opcode. Duplicate account
    entries are rejected, so the accounts each handler sees are distinct. -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    let a1 ← AccountView.nextCursor a0
    AccountView.requireNonDup a0
    AccountView.requireNonDup a1
    initVault a0 a1 progId ix.ptr ix.len
  else if op == 1 then
    SolanaM.require (n >= 3) Err.notEnoughAccountKeys
    let a1 ← AccountView.nextCursor a0
    let a2 ← AccountView.nextCursor a1
    AccountView.requireNonDup a0
    AccountView.requireNonDup a1
    AccountView.requireNonDup a2
    withdraw a0 a1 a2 progId ix.ptr ix.len
  else
    SolanaM.fail Err.invalidInstructionData

/-! ## 3. Theorems about the handlers

These are statements about `initVault` and `withdraw` themselves, the code that is compiled
to `build/vesting.so`, run against lean-svm's model of Solana memory (`SvmState`). -/

/-! ### Vocabulary for machine state -/

/-- The u64 at byte `off` of `acc`'s data. -/
def dataU64 (s : SvmState) (acc : AccountView) (off : UInt64) : UInt64 :=
  s.readU64 (acc + (ABI.accDataOffset + off))

/-- `acc`'s lamport balance. -/
def lamportsOf (s : SvmState) (acc : AccountView) : UInt64 :=
  s.readU64 (acc + ABI.accLamportsOffset)

/-- `acc` signed the transaction. -/
def Signed (s : SvmState) (acc : AccountView) : Prop :=
  s.readU8 (acc + ABI.accIsSignerOffset) ≠ 0

/-- The 32-byte keys stored at `p` and `q` are equal (compared as four u64 words). -/
def SameKey (s : SvmState) (p q : Ptr) : Prop :=
  s.readU64 p = s.readU64 q ∧ s.readU64 (p + 8) = s.readU64 (q + 8) ∧
  s.readU64 (p + 16) = s.readU64 (q + 16) ∧ s.readU64 (p + 24) = s.readU64 (q + 24)

/-- The 32-byte key stored at `p` is the Clock sysvar's address. -/
def IsClockKey (s : SvmState) (p : Ptr) : Prop :=
  s.readU64 p = clockKey0 ∧ s.readU64 (p + 8) = clockKey1 ∧
  s.readU64 (p + 16) = clockKey2 ∧ s.readU64 (p + 24) = clockKey3

/-! ### Toolkit: reading a successful run backwards

A `SolanaM` step maps a state to `ok value state'` or `err code state'`. Each `step_*` lemma
peels one operation off the front of a run that ended in `ok`, and says what that operation
must have seen. Reads and checks never change the state, so `s` stays the same throughout. -/

section Toolkit
variable {α β : Type} {s s' : SvmState} {b : β}

theorem bind_ok {m : SolanaM α} {f : α → SolanaM β}
    (h : (m >>= f) s = .ok b s') : ∃ a s₁, m s = .ok a s₁ ∧ f a s₁ = .ok b s' := by
  change SolanaM.bind m f s = .ok b s' at h
  unfold SolanaM.bind at h
  cases hm : m s with
  | ok a s₁ => rw [hm] at h; exact ⟨a, s₁, rfl, h⟩
  | err c s₁ => rw [hm] at h; simp at h

/-- Peel off an operation that returns `v` without touching the state. -/
theorem step_read {m : SolanaM α} {v : α} {f : α → SolanaM β}
    (hm : m s = .ok v s) (h : (m >>= f) s = .ok b s') : f v s = .ok b s' := by
  obtain ⟨a, s₁, h₁, h₂⟩ := bind_ok h
  rw [hm] at h₁
  cases h₁
  exact h₂

theorem step_load8 {p : Ptr} {f : UInt8 → SolanaM β}
    (h : (rawLoadU8 p >>= f) s = .ok b s') : f (s.readU8 p) s = .ok b s' :=
  step_read rfl h

theorem step_load64 {p : Ptr} {f : UInt64 → SolanaM β}
    (h : (rawLoadU64 p >>= f) s = .ok b s') : f (s.readU64 p) s = .ok b s' :=
  step_read rfl h

theorem step_isSigner {acc : AccountView} {f : Bool → SolanaM β}
    (h : (AccountView.isSigner acc >>= f) s = .ok b s') :
    f (s.readU8 (acc + ABI.accIsSignerOffset) != 0) s = .ok b s' :=
  step_read rfl h

theorem step_isWritable {acc : AccountView} {f : Bool → SolanaM β}
    (h : (AccountView.isWritable acc >>= f) s = .ok b s') :
    f (s.readU8 (acc + ABI.accIsWritableOffset) != 0) s = .ok b s' :=
  step_read rfl h

/-- A `require c` that passed means `c` held. -/
theorem step_require {c : Bool} {e : UInt64} {f : Unit → SolanaM β}
    (h : (SolanaM.require c e >>= f) s = .ok b s') : c = true ∧ f () s = .ok b s' := by
  obtain ⟨u, s₁, h₁, h₂⟩ := bind_ok h
  unfold SolanaM.require at h₁
  cases c
  · simp [SolanaM.fail] at h₁
  · simp only [SolanaM.pure, ↓reduceIte, SvmStep.ok.injEq] at h₁
    obtain ⟨-, rfl⟩ := h₁
    exact ⟨rfl, h₂⟩

theorem ite_app {c : Prop} [Decidable c] (f g : SolanaM α) (s : SvmState) :
    (if c then f else g) s = if c then f s else g s := by
  split <;> rfl

theorem pubkeyEq_ok {p q : Ptr} {r : Bool}
    (h : pubkeyEq p q s = .ok r s') : s' = s ∧ (r = true → SameKey s p q) := by
  unfold pubkeyEq at h
  simp only [Bind.bind, Pure.pure, SolanaM.bind, rawLoadU64, ite_app, SolanaM.pure] at h
  unfold SameKey
  repeat' split at h
  all_goals
    simp only [SvmStep.ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, fun hr => ?_⟩
    simp_all

theorem step_pubkeyEq {p q : Ptr} {f : Bool → SolanaM β}
    (h : (pubkeyEq p q >>= f) s = .ok b s') :
    ∃ r, (r = true → SameKey s p q) ∧ f r s = .ok b s' := by
  obtain ⟨r, s₁, h₁, h₂⟩ := bind_ok h
  obtain ⟨rfl, hr⟩ := pubkeyEq_ok h₁
  exact ⟨r, hr, h₂⟩

theorem isClockSysvar_ok {acc : AccountView} {r : Bool}
    (h : isClockSysvar acc s = .ok r s') :
    s' = s ∧ (r = true → IsClockKey s (acc + ABI.accKeyOffset)) := by
  unfold isClockSysvar at h
  simp only [Bind.bind, Pure.pure, SolanaM.bind, rawLoadU64, SolanaM.pure,
    SvmStep.ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, fun hr => ?_⟩
  unfold IsClockKey
  simp_all [AccountView.keyPtr]

theorem step_isClockSysvar {acc : AccountView} {f : Bool → SolanaM β}
    (h : (isClockSysvar acc >>= f) s = .ok b s') :
    ∃ r, (r = true → IsClockKey s (acc + ABI.accKeyOffset)) ∧ f r s = .ok b s' := by
  obtain ⟨r, s₁, h₁, h₂⟩ := bind_ok h
  obtain ⟨rfl, hr⟩ := isClockSysvar_ok h₁
  exact ⟨r, hr, h₂⟩

theorem step_store64 {p v : UInt64} {f : Unit → SolanaM β}
    (h : (rawStoreU64 p v >>= f) s = .ok b s') : f () (s.writeU64 p v) = .ok b s' := by
  obtain ⟨u, s₁, h₁, h₂⟩ := bind_ok h
  simp only [rawStoreU64, SvmStep.ok.injEq] at h₁
  obtain ⟨-, rfl⟩ := h₁
  exact h₂

theorem store64_ok {p v : UInt64} {u : Unit}
    (h : rawStoreU64 p v s = .ok u s') : s' = s.writeU64 p v := by
  simp only [rawStoreU64, SvmStep.ok.injEq] at h
  exact h.2.symm

/-- If `a ≤ a + b` in 64-bit arithmetic, the addition did not wrap around. -/
theorem toNat_add_of_le_add {a b : UInt64} (h : a ≤ a + b) :
    (a + b).toNat = a.toNat + b.toNat := by
  have h' := UInt64.le_iff_toNat_le.mp h
  rw [UInt64.toNat_add] at h' ⊢
  have ha := UInt64.toNat_lt a
  have hb := UInt64.toNat_lt b
  omega

end Toolkit

/-! ### The theorems -/

/-- **Initialize is safe.** If it succeeds:
    1. whoever holds the vesting account's key signed (nobody else can set the schedule);
    2. the account was empty, so a live schedule is never overwritten;
    3. the duration is between 1 and 2^32 slots; and
    4. the account already held every lamport it promises to pay out. -/
theorem initVault_safe (vesting beneficiary progId ixPtr ixLen : UInt64) (s s' : SvmState)
    (h : initVault vesting beneficiary progId ixPtr ixLen s = .ok () s') :
    Signed s vesting ∧
    dataU64 s vesting vStatus = 0 ∧
    (s.readU64 (ixPtr + 17) ≠ 0 ∧ s.readU64 (ixPtr + 17) ≤ maxDuration) ∧
    s.readU64 (ixPtr + 1) ≤ lamportsOf s vesting := by
  unfold initVault at h
  replace h := step_isSigner h;   obtain ⟨hSig, h⟩ := step_require h
  replace h := step_isWritable h; obtain ⟨-, h⟩ := step_require h
  obtain ⟨_, -, h⟩ := step_pubkeyEq h; obtain ⟨-, h⟩ := step_require h
  replace h := step_load64 h;     obtain ⟨-, h⟩ := step_require h
  replace h := step_load64 h;     obtain ⟨hEmpty, h⟩ := step_require h
  obtain ⟨-, h⟩ := step_require h
  replace h := step_load64 h
  replace h := step_load64 h
  replace h := step_load64 h
  obtain ⟨hDur, h⟩ := step_require h
  replace h := step_load64 h;     obtain ⟨hFunded, -⟩ := step_require h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Signed] using hSig
  · simpa [dataU64] using hEmpty
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hDur
    simpa using hDur
  · simpa [lamportsOf] using hFunded

/-- **Withdraw is safe.** If a withdrawal succeeds:
    1. the beneficiary signed;
    2. the vault names exactly this beneficiary;
    3. the time came from the real Clock sysvar; and
    4. everything withdrawn so far, including this withdrawal, is within the schedule:
       `withdrawn + amount ≤ vestedSpec(total, start, duration, now)`, in exact arithmetic.

    There are no hypotheses beyond "it succeeded". -/
theorem withdraw_safe (beneficiary vesting clock progId ixPtr ixLen : UInt64) (s s' : SvmState)
    (h : withdraw beneficiary vesting clock progId ixPtr ixLen s = .ok () s') :
    Signed s beneficiary ∧
    SameKey s (vesting + ABI.accDataOffset + vBeneficiary) (beneficiary + ABI.accKeyOffset) ∧
    IsClockKey s (clock + ABI.accKeyOffset) ∧
    (dataU64 s vesting vWithdrawn).toNat + (s.readU64 (ixPtr + 1)).toNat ≤
      vestedSpec (dataU64 s vesting vTotal).toNat (dataU64 s vesting vStart).toNat
        (dataU64 s vesting vDuration).toNat (dataU64 s clock 0).toNat := by
  unfold withdraw at h
  -- who
  replace h := step_isSigner h; obtain ⟨hSig, h⟩ := step_require h
  -- which vault
  obtain ⟨_, -, h⟩ := step_pubkeyEq h; obtain ⟨-, h⟩ := step_require h
  replace h := step_load64 h; obtain ⟨-, h⟩ := step_require h
  replace h := step_load64 h; obtain ⟨-, h⟩ := step_require h
  obtain ⟨_, hKey, h⟩ := step_pubkeyEq h; obtain ⟨hKeyOk, h⟩ := step_require h
  replace h := step_isWritable h; obtain ⟨-, h⟩ := step_require h
  replace h := step_isWritable h; obtain ⟨-, h⟩ := step_require h
  -- when
  obtain ⟨_, hClk, h⟩ := step_isClockSysvar h; obtain ⟨hClkOk, h⟩ := step_require h
  replace h := step_load64 h
  -- how much
  obtain ⟨-, h⟩ := step_require h
  replace h := step_load64 h
  replace h := step_load64 h
  replace h := step_load64 h
  replace h := step_load64 h
  replace h := step_load64 h
  obtain ⟨hDur, h⟩ := step_require h
  obtain ⟨hNoWrap, h⟩ := step_require h
  obtain ⟨hVested, -⟩ := step_require h
  refine ⟨?_, hKey hKeyOk, hClk hClkOk, ?_⟩
  · simpa [Signed] using hSig
  · have hd := of_decide_eq_true hDur
    have hw := of_decide_eq_true hNoWrap
    have hv := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hVested)
    rw [toNat_add_of_le_add hw, vestedImpl_eq_spec _ _ _ _ hd] at hv
    simpa [dataU64] using hv

/-- **Withdraw moves exactly `amount`.** If a withdrawal succeeds, the vault loses exactly
    `amount` lamports, the beneficiary gains exactly `amount`, and the `withdrawn` counter goes
    up by exactly `amount`, all in exact arithmetic (no wraparound).

    The extra hypotheses say the two accounts sit at non-overlapping, non-wrapping addresses,
    which is how Solana lays out distinct accounts in program memory. -/
theorem withdraw_moves_exactly (beneficiary vesting clock progId ixPtr ixLen : UInt64)
    (s s' : SvmState)
    (hv : vesting ≤ 0xFFFFFFFFFFFF0000) (hb : beneficiary ≤ 0xFFFFFFFFFFFF0000)
    (hsep : vesting + 160 ≤ beneficiary ∨ beneficiary + 160 ≤ vesting)
    (h : withdraw beneficiary vesting clock progId ixPtr ixLen s = .ok () s') :
    (lamportsOf s' vesting).toNat + (s.readU64 (ixPtr + 1)).toNat =
      (lamportsOf s vesting).toNat ∧
    (lamportsOf s' beneficiary).toNat =
      (lamportsOf s beneficiary).toNat + (s.readU64 (ixPtr + 1)).toNat ∧
    (dataU64 s' vesting vWithdrawn).toNat =
      (dataU64 s vesting vWithdrawn).toNat + (s.readU64 (ixPtr + 1)).toNat := by
  unfold withdraw at h
  replace h := step_isSigner h; obtain ⟨-, h⟩ := step_require h
  obtain ⟨_, -, h⟩ := step_pubkeyEq h; obtain ⟨-, h⟩ := step_require h
  replace h := step_load64 h; obtain ⟨-, h⟩ := step_require h
  replace h := step_load64 h; obtain ⟨-, h⟩ := step_require h
  obtain ⟨_, -, h⟩ := step_pubkeyEq h; obtain ⟨-, h⟩ := step_require h
  replace h := step_isWritable h; obtain ⟨-, h⟩ := step_require h
  replace h := step_isWritable h; obtain ⟨-, h⟩ := step_require h
  obtain ⟨_, -, h⟩ := step_isClockSysvar h; obtain ⟨-, h⟩ := step_require h
  replace h := step_load64 h
  obtain ⟨-, h⟩ := step_require h
  replace h := step_load64 h
  replace h := step_load64 h
  replace h := step_load64 h
  replace h := step_load64 h
  replace h := step_load64 h
  obtain ⟨-, h⟩ := step_require h
  obtain ⟨hNoWrap, h⟩ := step_require h
  obtain ⟨-, h⟩ := step_require h
  -- the lamport moves
  replace h := step_load64 h; obtain ⟨hEnough, h⟩ := step_require h
  replace h := step_load64 h; obtain ⟨hNoWrap₂, h⟩ := step_require h
  replace h := step_store64 h
  replace h := step_store64 h
  have e := store64_ok h
  subst e
  -- The three writes land on three different 8-byte slots.
  have d₁ : vesting + (ABI.accDataOffset + vWithdrawn) + 8 ≤ vesting + ABI.accLamportsOffset ∨
      vesting + ABI.accLamportsOffset + 8 ≤ vesting + (ABI.accDataOffset + vWithdrawn) := by
    simp only [ABI.accDataOffset, vWithdrawn, ABI.accLamportsOffset]; bv_decide
  have d₂ : vesting + (ABI.accDataOffset + vWithdrawn) + 8 ≤ beneficiary + ABI.accLamportsOffset ∨
      beneficiary + ABI.accLamportsOffset + 8 ≤ vesting + (ABI.accDataOffset + vWithdrawn) := by
    simp only [ABI.accDataOffset, vWithdrawn, ABI.accLamportsOffset]; bv_decide
  have d₃ : beneficiary + ABI.accLamportsOffset + 8 ≤ vesting + ABI.accLamportsOffset ∨
      vesting + ABI.accLamportsOffset + 8 ≤ beneficiary + ABI.accLamportsOffset := by
    simp only [ABI.accLamportsOffset]; bv_decide
  have bW : vesting + (ABI.accDataOffset + vWithdrawn) ≤ 0xFFFFFFFFFFFFFFF7 := by
    simp only [ABI.accDataOffset, vWithdrawn]; bv_decide
  have bV : vesting + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7 := by
    simp only [ABI.accLamportsOffset]; bv_decide
  have bB : beneficiary + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7 := by
    simp only [ABI.accLamportsOffset]; bv_decide
  have hE := of_decide_eq_true hEnough
  have hW := of_decide_eq_true hNoWrap
  have hW₂ := of_decide_eq_true hNoWrap₂
  simp only [lamportsOf, dataU64]
  refine ⟨?_, ?_, ?_⟩
  · rw [SvmState.readU64_writeU64_disjoint _ _ _ _ d₁ bW bV,
      SvmState.readU64_writeU64_disjoint _ _ _ _ d₃ bB bV,
      SvmState.readU64_writeU64_same, UInt64.toNat_sub_of_le _ _ hE]
    have := UInt64.le_iff_toNat_le.mp hE
    omega
  · rw [SvmState.readU64_writeU64_disjoint _ _ _ _ d₂ bW bB,
      SvmState.readU64_writeU64_same, toNat_add_of_le_add hW₂]
  · rw [SvmState.readU64_writeU64_same, toNat_add_of_le_add hW]

end Starter.Vesting

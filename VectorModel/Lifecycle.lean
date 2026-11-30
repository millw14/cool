/-
  VectorModel.Lifecycle: accounts being created and removed, and what that does to nonces.

  Mirrors, at Blueshift's Vector f806f6c (github.com/blueshift-gg/vector, MIT):
    * `Initialize`      programs/vector/src/instructions/initialize.rs
    * `InitializeNonce` programs/vector/src/instructions/initialize_nonce.rs
    * `Withdraw`        programs/vector/src/instructions/withdraw.rs
    * `Close`           programs/vector/src/instructions/close.rs
    * the runtime removing an account left with no lamports at the end of a transaction
      (close.rs:13-14, Readme.md:336),
  on top of `Advance` exactly as `VectorModel/Model.lean` has it.

  The finding this file is about (VectorModel/FINDING-withdraw-fresh-vector.md):

    `Close` refuses to remove a vector in the slot it was created in (close.rs:71-73,
    `FreshVector`), so that an account "closed and created again never starts from a nonce it
    held before" (error.rs:34-37, state.rs:36-38, Readme.md:333). `Withdraw` empties a
    fixed-key vector with no such check (withdraw.rs:70-88; only `KeyRotates`, :76-78). The
    first nonce is SHA256(seed ‖ latest slot-hash entry) (initialize.rs:93, 166), the same all
    slot (state.rs:130-131), and `Initialize` is open to anyone (initialize.rs:23-24).

  What is proven here:
    * `withdraw_replay`: in the model of the program as it is (`fix = false`), [anyone's
      `Initialize` of v; the owner's transaction that advances v over its own nonce and leaves v
      gone; later, anyone's `Initialize` of v again], all in one slot, means the owner's
      transaction withdrew from v, v's key is fixed, v comes back exactly as it was created,
      first nonce included, and the very same `Advance` entry (same message, same signature) is
      accepted again. `withdraw_replay_advance`: the whole one-signer `Advance` is.
      `withdraw_replay_tx`: for `T = [Advance, Passthrough [Withdraw]]`, the whole of `T` commits
      again once the vector holds its lamports again. `Example` runs the attack end to end with a
      stand-in hash and verifier: the receiver is paid twice (`Example.replay_pays_twice`), and
      not at all with the fix (`Example.fixed_pays_nothing`, `Example.fixed_refuses`);
      `Example.withdraw_replay_applies` and `Example.withdraw_replay_tx_applies` instantiate the
      general theorems, so their hypotheses can all hold. `Example.oneTx_replay_pays_twice`: the
      one-transaction variant `[Initialize, Advance, Passthrough [Withdraw]]`, resubmitted
      unchanged, re-creates the vector itself and pays twice; with the fix it pays nothing
      (`Example.oneTx_fixed_pays_nothing`).
    * `withdraw_requires_signature`, `close_requires_signature`: a committed `Withdraw` or `Close`
      of a vector ran only after its transaction's first `Advance` verified a signature under the
      key the vector held in the world that `Advance` ran in (`passthroughL_requires_signature`).
    * `fixed_recreation_later_slot`: with the one check this report proposes (`Withdraw` refuses
      to empty a vector while `created ≥ slot`, as close.rs:73 does), every re-creation of an
      address happens in a later slot than its previous creation, so its creation input
      `seed ‖ entry` differs from every earlier life's (`fixed_creation_inputs_differ`), and for
      lives created by `Initialize` alone, so does its first nonce, given no collision between
      the two creation inputs (`fixed_first_nonces_differ`). `fixed_no_withdraw_replay`: the
      attack's second step, a vector gone in its creation slot, cannot happen.
    * `fixed_lives_never_share_a_nonce`: the guarantee the fix restores, "an account closed and
      created again never starts from a nonce it held before" (state.rs:36-38, error.rs:34-37,
      Readme.md:333), for lives created by `Initialize` alone. A life follows `Chain.lean`'s
      hash chain from its creation input along the signer steps of its committed transactions
      (`execTxL_own_nonce`, `stateAt_own_nonce`), and with `NoCollisionOn` over the two lives'
      chain inputs, no nonce of the one is a nonce of the other.
      `Example.fixed_lives_never_share_a_nonce_applies` instantiates it, all hypotheses
      included.
    * `nonce_recreation_later_slot`, `nonce_creation_inputs_differ`, `nonce_first_nonces_differ`:
      the same already holds for nonce accounts in the program as it is: `Close` is their only
      removal and checks `FreshNonce` (close.rs:67-69, state.rs:212-214).
    * `rotating_vector_never_removed`, `rotating_vector_has_no_nonce_account`: the `KeyRotates`
      checks (withdraw.rs:76-78, close.rs:74-77, initialize_nonce.rs:58-60) keep a Winternitz or
      XMSS vector for good, and no nonce account ever names one (the second assumes the address
      derivation separates fixed-key from rotating schemes on the run's own inputs).

  Not proven here: the same for lives whose creating transaction also advances the new vector
  (`fixed_first_nonces_differ` needs the account exactly as `Initialize` writes it), and a lemma
  that the `NoCollisionOn` set of `fixed_lives_never_share_a_nonce` holds exactly the bytes the
  lives' entries hashed (it is their chains' inputs; `Bridge.mem_ownInputs` is that lemma for a
  run of signer steps). The assumption on slot hashes is about the two creation slots only: as
  an assumption about all slots it could not hold, since `Env.entry` gives every slot 40 bytes.

  Modelled abstractly, as in Model.lean: the hash, the verifiers and the message (`Crypto`, and
  `Tx.message` is a parameter). Resubmitting the same instructions under another fee payer gives
  the same instructions sysvar, so the same message (advance.rs:146-166), when neither fee payer
  is an account of any instruction (`Sysvar.advanceMessage_feePayer_unlisted`; Readme.md:413);
  an account that signs and is listed, such as an `Initialize` payer, is a signer in the sysvar,
  so a replay needs its signature. Also abstract here: the address derivation (`Env.vaddr`),
  rent (`Env.rent`), and every instruction that is not Vector's own, except the System program's
  `Transfer` (anyone can send lamports to any address). Instructions of other programs are
  `Op.other`, which changes nothing in the model; on chain they can add lamports to accounts of
  the program, and a standalone System `CreateAccount` can assign a zeroed 72-byte account to
  the program, the state `InitializeNonce` starts from (folded into `.initializeNonce` here,
  see `Op.other`). A
  program that a `Passthrough` calls cannot call back into Vector's `Withdraw` or `Close` with
  the vector's signer privilege: the runtime refuses A → B → A reentrancy ("Reentrancy not
  allowed unless caller is calling itself", solana-program-runtime 4.3.2
  src/invoke_context.rs:295-297, 2.3.13 :280-281), and outside a `Passthrough` nothing signs for
  the vector address, a PDA. Not modelled: fees, the payer of `Initialize` (the model only funds
  the account), the runtime's rent-state check at the end of a transaction (it only rejects more
  transactions), Initialize's key validation, ML-DSA-44's `Grow` calls (they write identity bytes
  only, initialize.rs:176-192: `Initialize` here creates the complete account in one go), a
  `Passthrough` signer signing as its system PDA rather than as itself (passthrough.rs:236-242),
  u64 overflow, and which accounts a transaction must list or mark writable. The model refuses a
  `Withdraw` to its own vector even of 0 lamports, which the program lets through as a no-op
  (`runOp_withdraw_ok`).
-/
import VectorModel.Model
import VectorModel.Chain
import VectorModel.Theorems
import VectorModel.Bridge

namespace VectorModel
namespace Lifecycle

/-! ## Parameters -/

/-- What the lifecycle reads from outside the program. -/
structure Env where
  /-- `latest_slot_hash()` during slot `s` (state.rs:130-140): the newest entry of the
      SlotHashes sysvar, a slot (u64) and its hash. "It is the same for every instruction in a
      slot and different in the next" (state.rs:131). -/
  entry : Nat → Bytes
  entry40 : ∀ s, (entry s).length = 40
  /-- The vector address for a scheme and a seed:
      `find_program_address(["vector", [scheme], seed], program)` (initialize.rs:93-98). -/
  vaddr : Scheme → Bytes → Bytes
  /-- The rent-exempt minimum of a vector account of each scheme (initialize.rs:137-158 funds
      the account up to it). -/
  rent : Scheme → Nat
  rent_pos : ∀ s, 0 < rent s
  /-- The rent-exempt minimum of a `NonceAccount::LEN`-byte nonce account. -/
  nonceRent : Nat
  nonceRent_pos : 0 < nonceRent

/-! ## State -/

/-- The program's accounts, read as `Model.lean` reads them (`.other` is anything that is not a
    vector or nonce account of the program, a missing account included), and every address's
    lamports. -/
structure World where
  st : State
  lamports : Bytes → Nat

def setL (l : Bytes → Nat) (a : Bytes) (x : Nat) : Bytes → Nat :=
  fun b => if b = a then x else l b

/-- Move `amt` lamports from `src` to `dst`: debit, then credit. -/
def move (l : Bytes → Nat) (src dst : Bytes) (amt : Nat) : Bytes → Nat :=
  setL (setL l src (l src - amt)) dst (setL l src (l src - amt) dst + amt)

def isVec : Acct → Bool
  | .vector _ => true
  | _ => false

/-- The program's own errors and the runtime's, as far as the lifecycle tells them apart.
    `core` carries an error of `Model.lean`'s `Advance`. -/
inductive LErr where
  | core (e : Err)
  | missingSignature | invalidSeeds | alreadyInitialized | insufficientFunds
  | keyRotates | freshVector | unbalanced
  deriving DecidableEq, Repr

/-! ## Instructions -/

/-- The lifecycle instructions, and the System program's `Transfer`. They run top level, or
    inside a `Passthrough` (only `Advance` and `Passthrough` refuse to be called from another
    instruction, instructions/mod.rs:21-37). -/
inductive Op where
  /-- `Initialize` (initialize.rs): create the vector account `addr` for `key`. Anyone can,
      for any key (initialize.rs:23-24). -/
  | initialize (addr : Bytes) (scheme : Scheme) (key : Bytes)
  /-- `InitializeNonce` (initialize_nonce.rs), with the System `CreateAccount` before it that
      makes `nonce` a `NonceAccount::LEN`-byte account of the program (Readme.md:419). -/
  | initializeNonce (nonce vector : Bytes)
  /-- `Withdraw` (withdraw.rs): `lamports` from `vector` to `receiver`. -/
  | withdraw (vector receiver : Bytes) (lamports : Nat)
  /-- `Close` (close.rs): all of `vector`'s lamports, or with `nonce` that nonce account's,
      to `receiver`. -/
  | close (vector receiver : Bytes) (nonce : Option Bytes)
  /-- The System program's `Transfer`: it debits only an account that is not the program's. -/
  | transfer (source dest : Bytes) (lamports : Nat)
  /-- Any other instruction, of any other program. In the model it creates, removes and changes
      no account of the program and moves no lamports. On chain it may add lamports to any
      account, and a System `CreateAccount` may assign a zeroed `NonceAccount::LEN`-byte account
      to the program. That is the state `InitializeNonce` starts from, folded here into
      `.initializeNonce`; the program reads such an account as a nonce account whose vector field
      is zero (state.rs:187-190), which `InitializeNonce` treats as new
      (initialize_nonce.rs:75-78) and which no vector's entry can use (`ForeignNonce`,
      state.rs:209-211). No other program's instruction creates or removes a vector account. It
      cannot reach Vector's `Withdraw` or `Close` with a vector's signer privilege: the runtime
      refuses reentrancy (see the header). -/
  | other

/-- A top-level instruction. -/
inductive LIx where
  /-- `Advance`, exactly as in `Model.lean`. -/
  | advance (validUntil : Nat) (entries : List Entry)
  /-- `Passthrough` (passthrough.rs), invoking `calls` with `signers` as signers. -/
  | passthrough (signers : List Bytes) (calls : List Op)
  | op (o : Op)

/-- A transaction: the slot it lands in, the message its `Advance` signers sign (a parameter, as
    in `Model.lean`), and its instructions. -/
structure Tx where
  slot : Nat
  message : Bytes
  ixs : List LIx

def LIx.ops : LIx → List Op
  | .advance _ _ => []
  | .passthrough _ calls => calls
  | .op o => [o]

/-! ## Semantics -/

/-- A vector's first nonce, `SHA256(seed ‖ latest slot-hash entry)` with `seed = SHA256(key)`
    (initialize.rs:93, 166). -/
def firstNonce (E : Env) (C : Crypto) (slot : Nat) (key : Bytes) : Bytes :=
  C.hash (C.hash key ++ E.entry slot)

/-- A nonce account's first nonce, `SHA256("nonce" ‖ address ‖ latest slot-hash entry)`
    (state.rs:178-185): the hash of `Chain.lean`'s `naGenesis`. -/
def firstNonceAcct (E : Env) (C : Crypto) (slot : Nat) (na : Bytes) : Bytes :=
  C.hash (naGenesis na (E.entry slot))

/-- What `Initialize` writes (initialize.rs:163-172): the first nonce, the slot, the scheme and
    the key. (The scheme's own encoding of the key is abstracted, as in `Model.lean`.) -/
def newVector (E : Env) (C : Crypto) (slot : Nat) (s : Scheme) (key : Bytes) : VectorAcct :=
  { scheme := s, nonce := firstNonce E C slot key, key := key, nextLeaf := 0, created := slot }

/-- What `InitializeNonce` writes (initialize_nonce.rs:72-80, state.rs:178-185). -/
def newNonce (E : Env) (C : Crypto) (slot : Nat) (na vec : Bytes) : NonceAcct :=
  { nonce := firstNonceAcct E C slot na, vector := vec, created := slot }

/-- One lifecycle instruction. `signers` are the accounts it runs signed by: a `Passthrough`'s
    signers inside one, none at top level (a vector address is a PDA and has no key). `fix`
    selects the program: `false` is f806f6c; `true` adds to `Withdraw` the check this report
    proposes, mirroring close.rs:73. -/
def runOp (E : Env) (C : Crypto) (fix : Bool) (slot : Nat) (signers : List Bytes) (w : World) :
    Op → Except LErr World
  | .initialize a s key =>
    -- initialize.rs:93-98: the address is derived from the scheme and the key.
    if a = E.vaddr s (C.hash key) then
      match w.st.acct a with
      -- initialize.rs:80-85 and pinocchio-system 0.6.1 lib.rs:158-188: an address that is not
      -- the program's and holds no data is created, funding only the shortfall.
      | .other => .ok ⟨w.st.set a (.vector (newVector E C slot s key)),
                       setL w.lamports a (max (w.lamports a) (E.rent s))⟩
      | _ => .error .alreadyInitialized
    else .error .invalidSeeds
  | .initializeNonce na vec =>
    match w.st.acct na with
    | .other =>
      match w.st.acct vec with
      | .vector v =>
        -- initialize_nonce.rs:58-60.
        if v.scheme.rotates then .error .keyRotates
        else .ok ⟨w.st.set na (.nonce (newNonce E C slot na vec)),
                  setL w.lamports na (max (w.lamports na) E.nonceRent)⟩
      | _ => .error (.core .invalidAccount)
    -- initialize_nonce.rs:53-55, 76-78: an account that is already the program's.
    | _ => .error .alreadyInitialized
  | .withdraw vec recv amt =>
    -- withdraw.rs:45-47.
    if vec ∈ signers then
      match w.st.acct vec with
      -- withdraw.rs:51: a complete vector account of the program.
      | .vector v =>
        -- withdraw.rs:71-75.
        if w.lamports vec < amt then .error .insufficientFunds
        -- withdraw.rs:76-78: the only check on emptying the account.
        else if v.scheme.rotates = true ∧ w.lamports vec - amt = 0 then .error .keyRotates
        -- The proposed fix: refuse to empty it in the slot it was created in (close.rs:73).
        else if fix = true ∧ w.lamports vec - amt = 0 ∧ slot ≤ v.created then
          .error .freshVector
        -- withdraw.rs:42-44: the runtime refuses an instruction that changes its total.
        else if recv = vec then .error .unbalanced
        else .ok ⟨w.st, move w.lamports vec recv amt⟩
      | _ => .error (.core .invalidAccount)
    else .error .missingSignature
  | .close vec recv no =>
    -- close.rs:51-53.
    if vec ∈ signers then
      match w.st.acct vec with
      -- close.rs:61.
      | .vector v =>
        match no with
        | some na =>
          -- close.rs:67-70 and `NonceAccount::borrow` (state.rs:203-216).
          match w.st.acct na with
          | .nonce n =>
            if n.vector ≠ vec then .error (.core .foreignNonce)
            else if slot ≤ n.created then .error (.core .freshNonce)
            else if recv = na then .error .unbalanced
            else .ok ⟨w.st, move w.lamports na recv (w.lamports na)⟩
          | _ => .error (.core .invalidAccount)
        | none =>
          -- close.rs:71-73.
          if slot ≤ v.created then .error .freshVector
          -- close.rs:74-77.
          else if v.scheme.rotates = true then .error .keyRotates
          else if recv = vec then .error .unbalanced
          else .ok ⟨w.st, move w.lamports vec recv (w.lamports vec)⟩
      | _ => .error (.core .invalidAccount)
    else .error .missingSignature
  | .transfer src dst amt =>
    match w.st.acct src with
    | .other =>
      if w.lamports src < amt then .error .insufficientFunds
      else .ok ⟨w.st, move w.lamports src dst amt⟩
    | _ => .error (.core .invalidAccount)
  | .other => .ok w

/-- The transaction's first `Advance` (passthrough.rs:146-153). -/
def firstAdvanceL : List LIx → Option (List Entry)
  | [] => none
  | .advance _ es :: _ => some es
  | _ :: rest => firstAdvanceL rest

/-- `Passthrough::headers` (passthrough.rs:142-176), as `passthroughAuthorized` in `Model.lean`:
    the first `Advance` comes earlier and lists every signer. -/
def authorized (before : List LIx) (signers : List Bytes) : Bool :=
  match firstAdvanceL before with
  | none => false
  | some es => signers.all fun a => es.any fun e => e.vector = a

/-- Run one top-level instruction; `ixs` is the transaction and `p` this instruction's index. -/
def execLIx (E : Env) (C : Crypto) (fix : Bool) (slot : Nat) (m : Bytes) (ixs : List LIx)
    (p : Nat) (w : World) : LIx → Except LErr World
  | .advance vu es =>
    match advance C slot vu m es w.st with
    | .ok st' => .ok ⟨st', w.lamports⟩
    | .error e => .error (.core e)
  | .passthrough signers calls =>
    -- passthrough.rs:84-86 (a signer), 17-19 and 101-103 (at most 16), 160 (each a complete
    -- vector account), 161-168 (each listed by the first `Advance`, which comes earlier).
    if !signers.isEmpty && decide (signers.length ≤ 16) &&
        signers.all (fun a => isVec (w.st.acct a)) && authorized (ixs.take p) signers then
      calls.foldlM (runOp E C fix slot signers) w
    else .error (.core .notAdvanced)
  | .op o => runOp E C fix slot [] w o

def execFromL (E : Env) (C : Crypto) (fix : Bool) (slot : Nat) (m : Bytes) (ixs : List LIx) :
    Nat → List LIx → World → Except LErr World
  | _, [], w => .ok w
  | p, ix :: rest, w =>
    match execLIx E C fix slot m ixs p w ix with
    | .ok w' => execFromL E C fix slot m ixs (p + 1) rest w'
    | .error e => .error e

/-- The end of a transaction: the runtime removes every account left with no lamports
    (close.rs:13-14, Readme.md:336; Agave solana-svm 2.3.13 account_loader.rs:246-262 and
    solana-accounts-db 2.3.13 accounts_db.rs:4636-4643 load such an account as missing). -/
def sweep (w : World) : World :=
  ⟨⟨fun b => if w.lamports b = 0 then .other else w.st.acct b⟩, w.lamports⟩

/-- A transaction is atomic: the first error aborts all of it. -/
def execTxL (E : Env) (C : Crypto) (fix : Bool) (t : Tx) (w : World) : Except LErr World :=
  match execFromL E C fix t.slot t.message t.ixs 0 t.ixs w with
  | .ok w' => .ok (sweep w')
  | .error e => .error e

/-- A failed transaction changes nothing modelled here (its fee is not modelled). -/
def stepTx (E : Env) (C : Crypto) (fix : Bool) (w : World) (t : Tx) : World :=
  match execTxL E C fix t w with
  | .ok w' => w'
  | .error _ => w

/-- A run: the transactions submitted, in order, from `w₀`. `stateAt … k` is the state after
    the first `k` of them. -/
def stateAt (E : Env) (C : Crypto) (fix : Bool) (w₀ : World) (txs : Nat → Tx) : Nat → World
  | 0 => w₀
  | k + 1 => stepTx E C fix (stateAt E C fix w₀ txs k) (txs k)

/-- No account of the program is left with no lamports, as after any committed transaction. -/
def Swept (w : World) : Prop := ∀ b, w.lamports b = 0 → w.st.acct b = .other


/-! ## Basic facts -/

section Basic

theorem acct_set_same (st : State) (a : Bytes) (x : Acct) : (st.set a x).acct a = x := by
  simp [State.set]

theorem acct_set_other (st : State) {a b : Bytes} (x : Acct) (h : b ≠ a) :
    (st.set a x).acct b = st.acct b := by
  simp [State.set, h]

theorem setL_same (l : Bytes → Nat) (a : Bytes) (x : Nat) : setL l a x a = x := by
  simp [setL]

theorem setL_other (l : Bytes → Nat) {a b : Bytes} (x : Nat) (h : b ≠ a) : setL l a x b = l b := by
  simp [setL, h]

theorem move_other {l : Bytes → Nat} {src dst b : Bytes} (amt : Nat) (h₁ : b ≠ src)
    (h₂ : b ≠ dst) : move l src dst amt b = l b := by
  simp [move, setL, h₁, h₂]

theorem move_src {l : Bytes → Nat} {src dst : Bytes} (amt : Nat) (h : src ≠ dst) :
    move l src dst amt src = l src - amt := by
  simp [move, setL, h]

theorem move_dst {l : Bytes → Nat} {src dst : Bytes} (amt : Nat) (h : src ≠ dst) :
    move l src dst amt dst = l dst + amt := by
  simp [move, setL, Ne.symm h]

/-- Only the source loses lamports. -/
theorem move_ge {l : Bytes → Nat} {src dst b : Bytes} (amt : Nat) (h : b ≠ src) :
    l b ≤ move l src dst amt b := by
  simp only [move, setL]
  by_cases hd : b = dst
  · subst hd; simp [h]
  · simp [h, hd]

end Basic


/-! ## What `Advance` keeps -/

section AdvanceFacts

variable {C : Crypto}

/-- `Same x y`: `y` is what `x` can become in a transaction: the same kind of account, with the
    same scheme and creation slot (a vector), or the same vector and creation slot (a nonce
    account). -/
def Same : Acct → Acct → Prop
  | .vector v, .vector v' => v'.scheme = v.scheme ∧ v'.created = v.created
  | .nonce n, .nonce n' => n'.vector = n.vector ∧ n'.created = n.created
  | .other, .other => True
  | _, _ => False

theorem Same.refl : ∀ x, Same x x
  | .vector _ => ⟨rfl, rfl⟩
  | .nonce _ => ⟨rfl, rfl⟩
  | .other => trivial

theorem Same.trans {x y z : Acct} (h₁ : Same x y) (h₂ : Same y z) : Same x z := by
  cases x <;> cases y <;> cases z <;> simp only [Same] at h₁ h₂ ⊢ <;>
    first
    | trivial
    | exact ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem schemeAdvance_keeps {v v' : VectorAcct} {msg nk sig : Bytes}
    (h : schemeAdvance C v msg nk sig = .ok v') : v'.scheme = v.scheme ∧ v'.created = v.created := by
  unfold schemeAdvance at h
  cases hs : v.scheme <;> simp only [hs] at h <;> repeat' split at h
  all_goals first
    | (simp only [Except.ok.injEq] at h; subst h; first | exact ⟨rfl, rfl⟩ | exact ⟨hs, rfl⟩)
    | (simp at h; done)

/-- A scheme step that succeeds verified the signature, by the account's key, over `msg`. -/
theorem schemeAdvance_verify {v v' : VectorAcct} {msg nk sig : Bytes}
    (h : schemeAdvance C v msg nk sig = .ok v') : C.verify v.scheme v.key msg sig = true := by
  unfold schemeAdvance at h
  cases hs : v.scheme <;> simp only [hs] at h <;> repeat' split at h
  all_goals first | simp_all | skip

/-- Ed25519, EIP-191, secp256k1, Falcon-512 and ML-DSA-44 keep their key: a scheme step changes
    nothing. -/
theorem schemeAdvance_fixed {v v' : VectorAcct} {msg nk sig : Bytes}
    (hr : v.scheme.rotates = false) (h : schemeAdvance C v msg nk sig = .ok v') : v' = v := by
  unfold schemeAdvance at h
  cases hs : v.scheme <;> simp only [hs] at h
  case winternitz => simp [hs, Scheme.rotates] at hr
  case xmss => simp [hs, Scheme.rotates] at hr
  all_goals
    split at h
    · simp only [Except.ok.injEq] at h; exact h.symm
    · simp at h

theorem advanceEntry_same {m : Bytes} {slot : Nat} {st st' : State} {e : Entry}
    (h : advanceEntry C m slot st e = .ok st') (b : Bytes) : Same (st.acct b) (st'.acct b) := by
  unfold advanceEntry at h
  cases hv : st.acct e.vector with
  | vector v =>
    cases hna : e.nonceAcct with
    | none =>
      simp only [hv, hna] at h
      split at h
      · simp at h
      · split at h
        · rename_i v' hsa
          simp only [Except.ok.injEq] at h
          subst h
          by_cases hb : b = e.vector
          · subst hb; rw [acct_set_same, hv]
            exact ⟨(schemeAdvance_keeps hsa).1, (schemeAdvance_keeps hsa).2⟩
          · rw [acct_set_other _ _ hb]; exact Same.refl _
        · simp at h
    | some na =>
      simp only [hv, hna] at h
      split at h
      · simp at h
      · cases hn : st.acct na with
        | nonce n =>
          simp only [hn] at h
          split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · rename_i v' hsa
                simp only [Except.ok.injEq] at h
                subst h
                by_cases hb : b = na
                · subst hb; rw [acct_set_same, hn]; exact ⟨rfl, rfl⟩
                · rw [acct_set_other _ _ hb]
                  by_cases hb' : b = e.vector
                  · subst hb'; rw [acct_set_same, hv]; exact schemeAdvance_keeps hsa
                  · rw [acct_set_other _ _ hb']; exact Same.refl _
              · simp at h
        | vector _ => simp [hn] at h
        | other => simp [hn] at h
  | nonce n => simp [hv] at h
  | other => simp [hv] at h

/-- An entry changes nothing but its vector and the nonce account it names. -/
theorem advanceEntry_frame {m : Bytes} {slot : Nat} {st st' : State} {e : Entry}
    (h : advanceEntry C m slot st e = .ok st') {b : Bytes}
    (hb : b ≠ e.vector) (hb' : e.nonceAcct ≠ some b) : st'.acct b = st.acct b := by
  unfold advanceEntry at h
  cases hv : st.acct e.vector with
  | vector v =>
    cases hna : e.nonceAcct with
    | none =>
      simp only [hv, hna] at h
      split at h
      · simp at h
      · split at h
        · simp only [Except.ok.injEq] at h; subst h; exact acct_set_other _ _ hb
        · simp at h
    | some na =>
      simp only [hv, hna] at h
      split at h
      · simp at h
      · cases hn : st.acct na with
        | nonce n =>
          simp only [hn] at h
          split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp only [Except.ok.injEq] at h; subst h
                have hbna : b ≠ na := fun hh => hb' (by rw [hna, hh])
                rw [acct_set_other _ _ hbna, acct_set_other _ _ hb]
              · simp at h
        | vector _ => simp [hn] at h
        | other => simp [hn] at h
  | nonce n => simp [hv] at h
  | other => simp [hv] at h

/-- The nonce account an entry names is one. -/
theorem advanceEntry_nonceAcct_is {m : Bytes} {slot : Nat} {st st' : State} {e : Entry}
    {na : Bytes} (h : advanceEntry C m slot st e = .ok st') (hna : e.nonceAcct = some na) :
    ∃ n, st.acct na = .nonce n := by
  unfold advanceEntry at h
  cases hv : st.acct e.vector with
  | vector v =>
    simp only [hv, hna] at h
    split at h
    · simp at h
    · cases hn : st.acct na with
      | nonce n => exact ⟨n, rfl⟩
      | vector _ => simp [hn] at h
      | other => simp [hn] at h
  | nonce n => simp [hv] at h
  | other => simp [hv] at h

/-- An entry over its vector's own nonce: what it checked, and what it wrote. -/
theorem advanceEntry_own_spec {m : Bytes} {slot : Nat} {st st' : State} {e : Entry}
    {v : VectorAcct} (h : advanceEntry C m slot st e = .ok st') (hno : e.nonceAcct = none)
    (hv : st.acct e.vector = .vector v) :
    e.nextKey.length = v.scheme.nextKeyLen ∧
    ∃ v', schemeAdvance C v (signed (digestOf C m v.nonce e.vector e.nextKey)) e.nextKey e.sig
        = .ok v' ∧
      st' = st.set e.vector (.vector { v' with nonce := digestOf C m v.nonce e.vector e.nextKey }) := by
  unfold advanceEntry at h
  simp only [hv, hno] at h
  split at h
  · simp at h
  · rename_i hlen
    split at h
    · rename_i v' hsa
      simp only [Except.ok.injEq] at h
      exact ⟨by simpa using hlen, v', hsa, h.symm⟩
    · simp at h

/-- And the converse: an entry over its vector's own nonce succeeds on any state where the
    vector account is the same. -/
theorem advanceEntry_own_of {m : Bytes} {slot : Nat} {st : State} {e : Entry} {v v' : VectorAcct}
    (hno : e.nonceAcct = none) (hv : st.acct e.vector = .vector v)
    (hlen : e.nextKey.length = v.scheme.nextKeyLen)
    (hsa : schemeAdvance C v (signed (digestOf C m v.nonce e.vector e.nextKey)) e.nextKey e.sig
        = .ok v') :
    advanceEntry C m slot st e =
      .ok (st.set e.vector (.vector { v' with nonce := digestOf C m v.nonce e.vector e.nextKey })) := by
  simp [advanceEntry, hv, hno, hlen, hsa]

theorem foldlM_entries_same {m : Bytes} {slot : Nat} :
    ∀ {es : List Entry} {st st' : State}, es.foldlM (advanceEntry C m slot) st = .ok st' →
      ∀ b, Same (st.acct b) (st'.acct b)
  | [], st, st', h, b => by cases h; exact Same.refl _
  | e :: es, st, st', h, b => by
    rw [List.foldlM_cons] at h
    cases hf : advanceEntry C m slot st e with
    | error err => rw [hf] at h; cases h
    | ok s₁ =>
      rw [hf] at h
      exact Same.trans (advanceEntry_same hf b) (foldlM_entries_same h b)

/-- An `Advance` keeps every account the same kind, scheme, vector and creation slot. -/
theorem advance_same {slot vu : Nat} {m : Bytes} {es : List Entry} {st st' : State}
    (h : advance C slot vu m es st = .ok st') (b : Bytes) : Same (st.acct b) (st'.acct b) := by
  unfold advance at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · exact foldlM_entries_same h b

end AdvanceFacts


/-! ## What one lifecycle instruction does -/

section OpFacts

variable {E : Env} {C : Crypto} {fix : Bool} {slot : Nat} {signers : List Bytes}

/-- One lifecycle instruction leaves every account of the program as it is. A free address can
    become only the vector `Initialize` writes, at the address derived from its scheme and key,
    or the nonce account `InitializeNonce` writes, for a vector whose key does not rotate. -/
theorem runOp_acct {w w' : World} {o : Op} (h : runOp E C fix slot signers w o = .ok w')
    (b : Bytes) :
    w'.st.acct b = w.st.acct b ∨
    (w.st.acct b = .other ∧
      ((∃ s key, o = .initialize b s key ∧ b = E.vaddr s (C.hash key) ∧
          w'.st.acct b = .vector (newVector E C slot s key)) ∨
       (∃ vec v, o = .initializeNonce b vec ∧ w.st.acct vec = .vector v ∧
          v.scheme.rotates = false ∧ w'.st.acct b = .nonce (newNonce E C slot b vec)))) := by
  cases o with
  | «initialize» a s key =>
    simp only [runOp] at h
    split at h
    · rename_i ha
      cases hx : w.st.acct a with
      | other =>
        simp only [hx, Except.ok.injEq] at h
        subst h
        by_cases hb : b = a
        · subst hb
          exact .inr ⟨hx, .inl ⟨s, key, rfl, ha, acct_set_same _ _ _⟩⟩
        · exact .inl (acct_set_other _ _ hb)
      | vector _ => simp [hx] at h
      | nonce _ => simp [hx] at h
    · simp at h
  | initializeNonce na vec =>
    simp only [runOp] at h
    cases hx : w.st.acct na with
    | other =>
      simp only [hx] at h
      cases hy : w.st.acct vec with
      | vector v =>
        simp only [hy] at h
        split at h
        · simp at h
        · rename_i hr
          simp only [Except.ok.injEq] at h
          subst h
          by_cases hb : b = na
          · subst hb
            exact .inr ⟨hx, .inr ⟨vec, v, rfl, hy, by simpa using hr, acct_set_same _ _ _⟩⟩
          · exact .inl (acct_set_other _ _ hb)
      | nonce _ => simp [hy] at h
      | other => simp [hy] at h
    | vector _ => simp [hx] at h
    | nonce _ => simp [hx] at h
  | withdraw vec recv amt =>
    simp only [runOp] at h
    repeat' split at h
    all_goals first
      | (simp only [Except.ok.injEq] at h; subst h; exact .inl rfl)
      | (simp at h; done)
  | close vec recv no =>
    simp only [runOp] at h
    repeat' split at h
    all_goals first
      | (simp only [Except.ok.injEq] at h; subst h; exact .inl rfl)
      | (simp at h; done)
  | transfer src dst amt =>
    simp only [runOp] at h
    repeat' split at h
    all_goals first
      | (simp only [Except.ok.injEq] at h; subst h; exact .inl rfl)
      | (simp at h; done)
  | other =>
    simp only [runOp, Except.ok.injEq] at h
    subst h
    exact .inl rfl

/-- Where one lifecycle instruction can take lamports from: a vector it withdraws from (never
    to zero if its key rotates; with the fix, never to zero in its creation slot), a vector it
    closes (past its creation slot, key fixed), a nonce account it closes (past its creation
    slot), or an account that is not the program's. -/
theorem runOp_lamports {w w' : World} {o : Op} (h : runOp E C fix slot signers w o = .ok w')
    (b : Bytes) :
    w.lamports b ≤ w'.lamports b ∨
    (∃ v, w.st.acct b = .vector v ∧ (∃ recv amt, o = .withdraw b recv amt) ∧
        (v.scheme.rotates = true → 0 < w'.lamports b) ∧
        (fix = true → w'.lamports b = 0 → v.created < slot)) ∨
    (∃ v, w.st.acct b = .vector v ∧ v.created < slot ∧ v.scheme.rotates = false) ∨
    (∃ n, w.st.acct b = .nonce n ∧ n.created < slot) ∨
    w.st.acct b = .other := by
  cases o with
  | «initialize» a s key =>
    simp only [runOp] at h
    split at h
    · cases hx : w.st.acct a with
      | other =>
        simp only [hx, Except.ok.injEq] at h
        subst h
        refine .inl ?_
        dsimp only
        by_cases hb : b = a
        · subst hb; rw [setL_same]; exact Nat.le_max_left _ _
        · rw [setL_other _ _ hb]; exact Nat.le_refl _
      | vector _ => simp [hx] at h
      | nonce _ => simp [hx] at h
    · simp at h
  | initializeNonce na vec =>
    simp only [runOp] at h
    cases hx : w.st.acct na with
    | other =>
      simp only [hx] at h
      cases hy : w.st.acct vec with
      | vector v =>
        simp only [hy] at h
        split at h
        · simp at h
        · simp only [Except.ok.injEq] at h
          subst h
          refine .inl ?_
          dsimp only
          by_cases hb : b = na
          · subst hb; rw [setL_same]; exact Nat.le_max_left _ _
          · rw [setL_other _ _ hb]; exact Nat.le_refl _
      | nonce _ => simp [hy] at h
      | other => simp [hy] at h
    | vector _ => simp [hx] at h
    | nonce _ => simp [hx] at h
  | withdraw vec recv amt =>
    simp only [runOp] at h
    split at h
    · cases hx : w.st.acct vec with
      | vector v =>
        simp only [hx] at h
        split at h
        · simp at h
        · split at h
          · simp at h
          · rename_i h2
            split at h
            · simp at h
            · rename_i h3
              split at h
              · simp at h
              · rename_i h4
                simp only [Except.ok.injEq] at h
                subst h
                by_cases hb : b = vec
                · subst hb
                  refine .inr (.inl ⟨v, hx, ⟨recv, amt, rfl⟩, fun hr => ?_, fun hf h0 => ?_⟩)
                  · simp only [move_src _ (Ne.symm h4)]
                    exact Nat.pos_of_ne_zero fun h0 => h2 ⟨hr, h0⟩
                  · simp only [move_src _ (Ne.symm h4)] at h0
                    exact Nat.lt_of_not_le fun hle => h3 ⟨hf, h0, hle⟩
                · exact .inl (move_ge _ hb)
      | nonce _ => simp [hx] at h
      | other => simp [hx] at h
    · simp at h
  | close vec recv no =>
    simp only [runOp] at h
    split at h
    · cases hx : w.st.acct vec with
      | vector v =>
        cases no with
        | some na =>
          cases hn : w.st.acct na with
          | nonce n =>
            simp only [hx, hn] at h
            split at h
            · simp at h
            · split at h
              · simp at h
              · rename_i hfresh
                split at h
                · simp at h
                · simp only [Except.ok.injEq] at h
                  subst h
                  by_cases hb : b = na
                  · subst hb
                    exact .inr (.inr (.inr (.inl ⟨n, hn, Nat.lt_of_not_le hfresh⟩)))
                  · exact .inl (move_ge _ hb)
          | vector _ => simp [hx, hn] at h
          | other => simp [hx, hn] at h
        | none =>
          simp only [hx] at h
          split at h
          · simp at h
          · rename_i hfresh
            split at h
            · simp at h
            · rename_i hrot
              split at h
              · simp at h
              · simp only [Except.ok.injEq] at h
                subst h
                by_cases hb : b = vec
                · subst hb
                  exact .inr (.inr (.inl ⟨v, hx, Nat.lt_of_not_le hfresh, by simpa using hrot⟩))
                · exact .inl (move_ge _ hb)
      | nonce _ => simp [hx] at h
      | other => simp [hx] at h
    · simp at h
  | transfer src dst amt =>
    simp only [runOp] at h
    cases hx : w.st.acct src with
    | other =>
      simp only [hx] at h
      split at h
      · simp at h
      · simp only [Except.ok.injEq] at h
        subst h
        by_cases hb : b = src
        · subst hb; exact .inr (.inr (.inr (.inr hx)))
        · exact .inl (move_ge _ hb)
    | vector _ => simp [hx] at h
    | nonce _ => simp [hx] at h
  | other =>
    simp only [runOp, Except.ok.injEq] at h
    subst h
    exact .inl (Nat.le_refl _)

end OpFacts


/-! ## Within one transaction -/

section TxFacts

variable {E : Env} {C : Crypto} {fix : Bool}

/-- A property kept by every lifecycle instruction that satisfies `Q` holds after a
    `Passthrough`'s calls. -/
theorem foldlM_runOp_inv {slot : Nat} {signers : List Bytes} {P : World → Prop} {Q : Op → Prop}
    (hop : ∀ w w' o, Q o → P w → runOp E C fix slot signers w o = .ok w' → P w') :
    ∀ {cs : List Op} {w w' : World}, (∀ o ∈ cs, Q o) →
      cs.foldlM (runOp E C fix slot signers) w = .ok w' → P w → P w'
  | [], w, w', _, h, hp => by cases h; exact hp
  | o :: cs, w, w', hq, h, hp => by
    rw [List.foldlM_cons] at h
    cases hf : runOp E C fix slot signers w o with
    | error err => rw [hf] at h; cases h
    | ok w₁ =>
      rw [hf] at h
      exact foldlM_runOp_inv hop (fun o' ho' => hq o' (List.mem_cons_of_mem _ ho')) h
        (hop w w₁ o (hq o List.mem_cons_self) hp hf)

/-- …and after top-level instructions, if every `Advance` keeps it too. -/
theorem execFromL_inv {slot : Nat} {m : Bytes} {ixs : List LIx} {P : World → Prop}
    {Q : Op → Prop}
    (hop : ∀ signers w w' o, Q o → P w → runOp E C fix slot signers w o = .ok w' → P w')
    (hadv : ∀ w st' vu es, P w → advance C slot vu m es w.st = .ok st' →
      P ⟨st', w.lamports⟩) :
    ∀ {rest : List LIx} {p : Nat} {w w' : World}, (∀ ix ∈ rest, ∀ o ∈ ix.ops, Q o) →
      execFromL E C fix slot m ixs p rest w = .ok w' → P w → P w'
  | [], _, w, w', _, h, hp => by
    simp only [execFromL, Except.ok.injEq] at h
    subst h
    exact hp
  | ix :: rest, p, w, w', hq, h, hp => by
    simp only [execFromL] at h
    split at h
    · rename_i w₁ hix
      refine execFromL_inv hop hadv (fun ix' h' => hq ix' (List.mem_cons_of_mem _ h')) h ?_
      have hq' := hq ix List.mem_cons_self
      cases ix with
      | advance vu es =>
        simp only [execLIx] at hix
        split at hix
        · rename_i st' hst
          simp only [Except.ok.injEq] at hix
          subst hix
          exact hadv w st' vu es hp hst
        · simp at hix
      | passthrough signers calls =>
        simp only [execLIx] at hix
        split at hix
        · exact foldlM_runOp_inv (hop signers) hq' hix hp
        · simp at hix
      | op o =>
        simp only [execLIx] at hix
        exact hop [] w w₁ o (hq' o (by simp [LIx.ops])) hp hix
    · simp at h

/-- A property kept by every instruction of a committed transaction holds once its instructions
    have run: they leave `wEnd`, which has the property, and the transaction leaves
    `sweep wEnd`. -/
theorem execTxL_inv {t : Tx} {w w' : World} {P : World → Prop} {Q : Op → Prop}
    (hop : ∀ signers w w' o, Q o → P w → runOp E C fix t.slot signers w o = .ok w' → P w')
    (hadv : ∀ w st' vu es, P w → advance C t.slot vu t.message es w.st = .ok st' →
      P ⟨st', w.lamports⟩)
    (hq : ∀ ix ∈ t.ixs, ∀ o ∈ ix.ops, Q o)
    (h : execTxL E C fix t w = .ok w') (hp : P w) :
    ∃ wEnd, execFromL E C fix t.slot t.message t.ixs 0 t.ixs w = .ok wEnd ∧ P wEnd ∧
      w' = sweep wEnd := by
  unfold execTxL at h
  split at h
  · rename_i wEnd hEnd
    simp only [Except.ok.injEq] at h
    exact ⟨wEnd, hEnd, execFromL_inv hop hadv hq hEnd hp, h.symm⟩
  · simp at h

theorem sweep_acct (w : World) (b : Bytes) :
    (sweep w).st.acct b = if w.lamports b = 0 then .other else w.st.acct b := rfl

theorem Same.other_right {x : Acct} (h : Same x .other) : x = .other := by
  cases x <;> simp_all [Same]

/-- **An account of the program stays what it is, or is gone.** After a committed transaction,
    an account of the program is either gone or the same kind of account, with the same scheme
    (a vector) or the same vector (a nonce account), and the same creation slot. -/
theorem execTxL_same {t : Tx} {w w' : World} (h : execTxL E C fix t w = .ok w') {b : Bytes}
    (hb : w.st.acct b ≠ .other) :
    w'.st.acct b = .other ∨ Same (w.st.acct b) (w'.st.acct b) := by
  obtain ⟨wEnd, _, hP, rfl⟩ := execTxL_inv (P := fun x => Same (w.st.acct b) (x.st.acct b))
    (Q := fun _ => True)
    (fun signers x x' o _ hx hop => by
      rcases runOp_acct hop b with heq | ⟨hother, _⟩
      · rw [heq]; exact hx
      · rw [hother] at hx; exact absurd (Same.other_right hx) hb)
    (fun x st' vu es hx hadv => Same.trans hx (advance_same hadv b))
    (fun _ _ _ _ => trivial) h (Same.refl _)
  rw [sweep_acct]
  split
  · exact .inl rfl
  · exact .inr hP

/-- Free, or created in slot `slot`. -/
def Fresh (slot : Nat) (x : Acct) : Prop :=
  x = .other ∨ (∃ v, x = .vector v ∧ v.created = slot) ∨ (∃ n, x = .nonce n ∧ n.created = slot)

theorem Fresh.of_same {slot : Nat} {x y : Acct} (hx : Fresh slot x) (h : Same x y) :
    Fresh slot y := by
  rcases hx with rfl | ⟨v, rfl, hv⟩ | ⟨n, rfl, hn⟩
  · cases y <;> simp_all [Same, Fresh]
  · cases y with
    | vector v' => exact .inr (.inl ⟨v', rfl, h.2.trans hv⟩)
    | _ => simp [Same] at h
  · cases y with
    | nonce n' => exact .inr (.inr ⟨n', rfl, h.2.trans hn⟩)
    | _ => simp [Same] at h

/-- **An account created in a transaction is created in its slot.** -/
theorem execTxL_fresh {t : Tx} {w w' : World} (h : execTxL E C fix t w = .ok w') {b : Bytes}
    (hb : w.st.acct b = .other) : Fresh t.slot (w'.st.acct b) := by
  obtain ⟨wEnd, _, hP, rfl⟩ := execTxL_inv (P := fun x => Fresh t.slot (x.st.acct b))
    (Q := fun _ => True)
    (fun signers x x' o _ hx hop => by
      rcases runOp_acct hop b with heq | ⟨_, ⟨s, key, _, _, hv⟩ | ⟨vec, v, _, _, _, hn⟩⟩
      · rw [heq]; exact hx
      · rw [hv]; exact .inr (.inl ⟨_, rfl, rfl⟩)
      · rw [hn]; exact .inr (.inr ⟨_, rfl, rfl⟩))
    (fun x st' vu es hx hadv => hx.of_same (advance_same hadv b))
    (fun _ _ _ _ => trivial) h (by rw [hb]; exact .inl rfl)
  rw [sweep_acct]
  split
  · exact .inl rfl
  · exact hP

/-- **A vector is removed only past its creation slot, unless a `Withdraw` empties it.** Say a
    vector holds lamports when a committed transaction starts and is gone when it ends. If the
    program has the fix, or none of the transaction's instructions is a `Withdraw` from that
    vector, the vector was created in an earlier slot than the transaction's: `Close` refuses a
    vector in its creation slot (close.rs:71-73), and so does the fixed `Withdraw` when it would
    empty it. Nothing else takes a vector's lamports. -/
theorem execTxL_removal {t : Tx} {w w' : World} (h : execTxL E C fix t w = .ok w')
    {a : Bytes} {v : VectorAcct}
    (hq : ∀ ix ∈ t.ixs, ∀ o ∈ ix.ops, fix = true ∨ ∀ r L, o ≠ .withdraw a r L)
    (hv : w.st.acct a = .vector v) (hpos : 0 < w.lamports a)
    (hgone : w'.st.acct a = .other) : v.created < t.slot := by
  obtain ⟨wEnd, _, ⟨⟨v', hv', hc⟩, hz⟩, rfl⟩ := execTxL_inv
    (P := fun x => (∃ v', x.st.acct a = .vector v' ∧ v'.created = v.created) ∧
      (x.lamports a = 0 → v.created < t.slot))
    (Q := fun o => fix = true ∨ ∀ r L, o ≠ .withdraw a r L)
    (fun signers x x' o hqo ⟨⟨v₁, hv₁, hc₁⟩, hz⟩ hop => by
      have hacct : x'.st.acct a = x.st.acct a := by
        rcases runOp_acct hop a with heq | ⟨hother, _⟩
        · exact heq
        · rw [hv₁] at hother; cases hother
      refine ⟨⟨v₁, hacct.trans hv₁, hc₁⟩, fun h0 => ?_⟩
      rcases runOp_lamports hop a with hle | ⟨v₂, hv₂, ⟨r, L, ho⟩, _, hfix⟩ |
          ⟨v₂, hv₂, hlt, _⟩ | ⟨n, hn, _⟩ | hother
      · exact hz (by omega)
      · rw [hv₁] at hv₂; cases hv₂; rw [← hc₁]
        rcases hqo with hf | hno
        · exact hfix hf h0
        · exact absurd ho (hno r L)
      · rw [hv₁] at hv₂; cases hv₂; rw [← hc₁]; exact hlt
      · rw [hv₁] at hn; cases hn
      · rw [hv₁] at hother; cases hother)
    (fun x st' vu es ⟨⟨v₁, hv₁, hc₁⟩, hz⟩ hadv => by
      have hs := advance_same hadv a
      rw [hv₁] at hs
      cases hx' : st'.acct a with
      | vector v₂ =>
        rw [hx'] at hs
        exact ⟨⟨v₂, rfl, hs.2.trans hc₁⟩, hz⟩
      | _ => rw [hx'] at hs; simp [Same] at hs)
    hq h ⟨⟨v, hv, rfl⟩, fun h0 => by omega⟩
  rw [sweep_acct] at hgone
  split at hgone
  · rename_i h0; exact hz h0
  · rw [hv'] at hgone; cases hgone

/-- **With the fix, a vector is removed only past its creation slot.** -/
theorem execTxL_fix_removal {t : Tx} {w w' : World} (h : execTxL E C true t w = .ok w')
    {a : Bytes} {v : VectorAcct} (hv : w.st.acct a = .vector v) (hpos : 0 < w.lamports a)
    (hgone : w'.st.acct a = .other) : v.created < t.slot :=
  execTxL_removal h (fun _ _ _ _ => .inl rfl) hv hpos hgone

/-- **A nonce account is removed only past its creation slot**, in the program as it is: `Close`
    is the only way to empty it, and `NonceAccount::borrow` refuses it in its creation slot
    (close.rs:67-69, state.rs:212-214). `Withdraw` takes only a vector account (withdraw.rs:51). -/
theorem execTxL_nonce_removal {t : Tx} {w w' : World} (h : execTxL E C fix t w = .ok w')
    {na : Bytes} {n : NonceAcct} (hn : w.st.acct na = .nonce n) (hpos : 0 < w.lamports na)
    (hgone : w'.st.acct na = .other) : n.created < t.slot := by
  obtain ⟨wEnd, _, ⟨⟨n', hn', hc⟩, hz⟩, rfl⟩ := execTxL_inv
    (P := fun x => (∃ n', x.st.acct na = .nonce n' ∧ n'.created = n.created) ∧
      (x.lamports na = 0 → n.created < t.slot))
    (Q := fun _ => True)
    (fun signers x x' o _ ⟨⟨n₁, hn₁, hc₁⟩, hz⟩ hop => by
      have hacct : x'.st.acct na = x.st.acct na := by
        rcases runOp_acct hop na with heq | ⟨hother, _⟩
        · exact heq
        · rw [hn₁] at hother; cases hother
      refine ⟨⟨n₁, hacct.trans hn₁, hc₁⟩, fun h0 => ?_⟩
      rcases runOp_lamports hop na with hle | ⟨v₂, hv₂, _⟩ | ⟨v₂, hv₂, _⟩ |
          ⟨n₂, hn₂, hlt⟩ | hother
      · exact hz (by omega)
      · rw [hn₁] at hv₂; cases hv₂
      · rw [hn₁] at hv₂; cases hv₂
      · rw [hn₁] at hn₂; cases hn₂; rw [← hc₁]; exact hlt
      · rw [hn₁] at hother; cases hother)
    (fun x st' vu es ⟨⟨n₁, hn₁, hc₁⟩, hz⟩ hadv => by
      have hs := advance_same hadv na
      rw [hn₁] at hs
      cases hx' : st'.acct na with
      | nonce n₂ =>
        rw [hx'] at hs
        exact ⟨⟨n₂, rfl, hs.2.trans hc₁⟩, hz⟩
      | _ => rw [hx'] at hs; simp [Same] at hs)
    (fun _ _ _ _ => trivial) h ⟨⟨n, hn, rfl⟩, fun h0 => by omega⟩
  rw [sweep_acct] at hgone
  split at hgone
  · rename_i h0; exact hz h0
  · rw [hn'] at hgone; cases hgone

/-- **A Winternitz or XMSS vector survives every transaction**, in the program as it is: if it
    holds lamports when a committed transaction starts, it is still there, with its scheme, at
    the end. `Withdraw` refuses to empty it (withdraw.rs:76-78) and `Close` refuses it
    (close.rs:77). -/
theorem execTxL_rotating_stays {t : Tx} {w w' : World} (h : execTxL E C fix t w = .ok w')
    {a : Bytes} {v : VectorAcct} (hv : w.st.acct a = .vector v) (hrot : v.scheme.rotates = true)
    (hpos : 0 < w.lamports a) : ∃ v', w'.st.acct a = .vector v' ∧ v'.scheme = v.scheme := by
  obtain ⟨wEnd, _, ⟨⟨v', hv', hs⟩, hpos'⟩, rfl⟩ := execTxL_inv
    (P := fun x => (∃ v', x.st.acct a = .vector v' ∧ v'.scheme = v.scheme) ∧ 0 < x.lamports a)
    (Q := fun _ => True)
    (fun signers x x' o _ ⟨⟨v₁, hv₁, hs₁⟩, hp⟩ hop => by
      have hacct : x'.st.acct a = x.st.acct a := by
        rcases runOp_acct hop a with heq | ⟨hother, _⟩
        · exact heq
        · rw [hv₁] at hother; cases hother
      refine ⟨⟨v₁, hacct.trans hv₁, hs₁⟩, ?_⟩
      rcases runOp_lamports hop a with hle | ⟨v₂, hv₂, _, hr, _⟩ | ⟨v₂, hv₂, _, hr⟩ |
          ⟨n, hn, _⟩ | hother
      · omega
      · rw [hv₁] at hv₂; cases hv₂; exact hr (by rw [hs₁]; exact hrot)
      · rw [hv₁] at hv₂; cases hv₂; rw [hs₁, hrot] at hr; cases hr
      · rw [hv₁] at hn; cases hn
      · rw [hv₁] at hother; cases hother)
    (fun x st' vu es ⟨⟨v₁, hv₁, hs₁⟩, hp⟩ hadv => by
      have hs := advance_same hadv a
      rw [hv₁] at hs
      cases hx' : st'.acct a with
      | vector v₂ =>
        rw [hx'] at hs
        exact ⟨⟨v₂, rfl, hs.1.trans hs₁⟩, hp⟩
      | _ => rw [hx'] at hs; simp [Same] at hs)
    (fun _ _ _ _ => trivial) h ⟨⟨v, hv, rfl⟩, hpos⟩
  refine ⟨v', ?_, hs⟩
  rw [sweep_acct]
  split
  · omega
  · exact hv'

end TxFacts


/-! ## Authorization: a `Withdraw` or a `Close` needs the vector's key

Here a `Passthrough` moves funds (`execLIx` runs its calls), unlike in `Model.lean`, where it
changes no account. So `passthrough_requires_signature` (`VectorModel/Theorems.lean`) is restated
for `execTxL`: a committed `Withdraw` or `Close` of a vector happened only after the first
`Advance` of its transaction verified that vector's key. The `Advance` need not start from the
transaction's starting world, as instructions before it can create the vector, so the statement
is about the world that `Advance` ran in. -/

section Authorization

variable {E : Env} {C : Crypto} {fix : Bool}

/-- **The world before instruction `i`.** If a run of top-level instructions succeeds, then for
    its instruction `ix` at index `i`, the instructions before it ran to some world `w₀`, and `ix`
    ran from `w₀`. -/
theorem execFromL_ok_at {slot : Nat} {m : Bytes} {ixs : List LIx} :
    ∀ {rest : List LIx} {k : Nat} {w w' : World},
      execFromL E C fix slot m ixs k rest w = .ok w' →
      ∀ i ix, rest[i]? = some ix →
        ∃ w₀ w₁, execFromL E C fix slot m ixs k (rest.take i) w = .ok w₀ ∧
          execLIx E C fix slot m ixs (k + i) w₀ ix = .ok w₁
  | [], _, _, _, _, i, ix, hi => by simp at hi
  | y :: ys, k, w, w', h, i, ix, hi => by
    simp only [execFromL] at h
    split at h
    · rename_i w₁ hy
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact ⟨w, w₁, rfl, by simpa using hy⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi
        obtain ⟨w₀, w₂, h₀, hs⟩ := execFromL_ok_at h i ix hi
        refine ⟨w₀, w₂, ?_, by rw [show k + (i + 1) = k + 1 + i by omega]; exact hs⟩
        simp only [List.take_succ_cons, execFromL, hy]
        exact h₀
    · simp at h

/-- If the first `Advance` of `l` has entries `es`, it sits at some index `q` and no instruction
    before `q` is an `Advance`. -/
theorem firstAdvanceL_first :
    ∀ {l : List LIx} {es : List Entry}, firstAdvanceL l = some es →
      ∃ (q : Nat) (vu : Nat), l[q]? = some (LIx.advance vu es) ∧
        ∀ r < q, ∀ vu' es', l[r]? ≠ some (LIx.advance vu' es')
  | [], _, h => by simp [firstAdvanceL] at h
  | .advance vu es' :: _, es, h => by
    simp only [firstAdvanceL, Option.some.injEq] at h
    subst h
    exact ⟨0, vu, rfl, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
  | .passthrough s c :: rest, es, h => by
    simp only [firstAdvanceL] at h
    obtain ⟨q, vu, hq, hfirst⟩ := firstAdvanceL_first h
    refine ⟨q + 1, vu, by simpa using hq, fun r hr vu' es' => ?_⟩
    cases r with
    | zero => simp
    | succ r => simpa using hfirst r (by omega) vu' es'
  | .op o :: rest, es, h => by
    simp only [firstAdvanceL] at h
    obtain ⟨q, vu, hq, hfirst⟩ := firstAdvanceL_first h
    refine ⟨q + 1, vu, by simpa using hq, fun r hr vu' es' => ?_⟩
    cases r with
    | zero => simp
    | succ r => simpa using hfirst r (by omega) vu' es'

/-- Each call of a `Passthrough` whose calls all succeed succeeded from some world. -/
theorem foldlM_runOp_mem {slot : Nat} {signers : List Bytes} {o : Op} :
    ∀ {cs : List Op} {w w' : World}, cs.foldlM (runOp E C fix slot signers) w = .ok w' →
      o ∈ cs → ∃ w₁ w₂, runOp E C fix slot signers w₁ o = .ok w₂
  | [], _, _, _, ho => absurd ho List.not_mem_nil
  | c :: cs, w, w', h, ho => by
    rw [List.foldlM_cons] at h
    cases hf : runOp E C fix slot signers w c with
    | error err => rw [hf] at h; cases h
    | ok w₁ =>
      rw [hf] at h
      rcases List.mem_cons.mp ho with rfl | ho
      · exact ⟨w, w₁, hf⟩
      · exact foldlM_runOp_mem h ho

/-- A `Withdraw` that succeeds was signed by its vector (withdraw.rs:45-47). -/
theorem runOp_withdraw_signer {slot : Nat} {signers : List Bytes} {w w' : World}
    {vec recv : Bytes} {amt : Nat}
    (h : runOp E C fix slot signers w (.withdraw vec recv amt) = .ok w') : vec ∈ signers := by
  simp only [runOp] at h
  split at h
  · assumption
  · simp at h

/-- A `Close` that succeeds was signed by its vector (close.rs:51-53). -/
theorem runOp_close_signer {slot : Nat} {signers : List Bytes} {w w' : World}
    {vec recv : Bytes} {no : Option Bytes}
    (h : runOp E C fix slot signers w (.close vec recv no) = .ok w') : vec ∈ signers := by
  simp only [runOp] at h
  split at h
  · assumption
  · simp at h

/-- **A `Passthrough` acts only for accounts whose key verified a signature in its transaction's
    first `Advance`** (passthrough.rs:142-176), for `execTxL`. If a transaction `t` commits from
    `w`, then for every account `a` its `Passthrough` at index `p` acts for:
    * the transaction's first `Advance` sits at an index `q < p`, and ran no later than its
      `valid_until`;
    * the instructions before it ran from `w` to the world `wq` it ran in;
    * it lists `a`, and its first entry `e` for `a` satisfies, against `wq`: `a` holds a vector
      account `v`, and `C.verify` accepted `e.sig` under `v`'s scheme and key over
      `signed (digestOf C t.message v.nonce a e.nextKey)`, or, over a nonce account of `a` that in
      `wq` was created before the slot, over the digest built on its signed nonce
      (`advance_signed_by_current_key`).
    `t.message` is a parameter here, as in `Model.lean`; `VectorModel/Binding.lean` computes it
    from the bytes for `Model.lean`'s transactions. -/
theorem passthroughL_requires_signature {t : Tx} {w w' : World}
    (h : execTxL E C fix t w = .ok w') {p : Nat} {signers : List Bytes} {calls : List Op}
    (hp : t.ixs[p]? = some (.passthrough signers calls)) {a : Bytes} (ha : a ∈ signers) :
    ∃ q < p, ∃ vu es wq, t.ixs[q]? = some (.advance vu es) ∧
      (∀ r < q, ∀ vu' es', t.ixs[r]? ≠ some (.advance vu' es')) ∧
      execFromL E C fix t.slot t.message t.ixs 0 (t.ixs.take q) w = .ok wq ∧ t.slot ≤ vu ∧
      ∃ pre e post, es = pre ++ e :: post ∧ (∀ x ∈ pre, x.vector ≠ a) ∧ e.vector = a ∧
        ∃ v, wq.st.acct a = .vector v ∧
          ((e.nonceAcct = none ∧
              C.verify v.scheme v.key (signed (digestOf C t.message v.nonce a e.nextKey)) e.sig
                = true) ∨
           (∃ na n, e.nonceAcct = some na ∧ wq.st.acct na = .nonce n ∧ n.vector = a ∧
              n.created < t.slot ∧
              C.verify v.scheme v.key
                (signed (digestOf C t.message (signedNonce C n.nonce v.nonce) a e.nextKey)) e.sig
                = true)) := by
  unfold execTxL at h
  split at h
  · rename_i wEnd hEnd
    obtain ⟨w₀, w₁, -, hpt⟩ := execFromL_ok_at hEnd p _ hp
    simp only [Nat.zero_add, execLIx] at hpt
    split at hpt
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨-, hauth⟩ := hcond
      unfold authorized at hauth
      cases hfa : firstAdvanceL (t.ixs.take p) with
      | none => rw [hfa] at hauth; cases hauth
      | some es =>
        rw [hfa] at hauth
        have hlisted : ∃ e ∈ es, e.vector = a := by
          have := List.all_eq_true.mp hauth a ha
          simpa [List.any_eq_true] using this
        obtain ⟨q, vu, hq, hbefore⟩ := firstAdvanceL_first hfa
        have hqp : q < p := by
          have := (List.getElem?_eq_some_iff.mp hq).1
          simp only [List.length_take] at this
          omega
        have hq' : t.ixs[q]? = some (.advance vu es) := by
          rw [List.getElem?_take] at hq
          simpa [hqp] using hq
        have hbefore' : ∀ r < q, ∀ vu' es', t.ixs[r]? ≠ some (.advance vu' es') := by
          intro r hr vu' es'
          have := hbefore r hr vu' es'
          rw [List.getElem?_take] at this
          simpa [show r < p by omega] using this
        obtain ⟨wq, wq', hwq, hadv⟩ := execFromL_ok_at hEnd q _ hq'
        simp only [execLIx] at hadv
        split at hadv
        · rename_i st' hst
          obtain ⟨hexp, hsig⟩ := advance_signed_by_current_key hst hlisted
          exact ⟨q, hqp, vu, es, wq, hq', hbefore', hwq, hexp, hsig⟩
        · cases hadv
    · cases hpt
  · cases h

/-- **A committed `Withdraw` of a vector needs the vector's key** (withdraw.rs:45-47,
    passthrough.rs:142-176). If a transaction `t` commits from `w` and a call of its `Passthrough`
    at index `p` is a `Withdraw` from `a`, then `a` signed that `Withdraw`, so the `Passthrough`
    acts for `a`, and `passthroughL_requires_signature`'s conclusion holds for `a`: its first entry
    in the transaction's first `Advance` had `C.verify` accept its signature under the key `a`
    held in the world that `Advance` ran in. At top level nothing signs for a vector (`execLIx`
    runs an `.op` with no signers), so a `Withdraw` there never succeeds. -/
theorem withdraw_requires_signature {t : Tx} {w w' : World} (h : execTxL E C fix t w = .ok w')
    {p : Nat} {signers : List Bytes} {calls : List Op}
    (hp : t.ixs[p]? = some (.passthrough signers calls)) {a r : Bytes} {L : Nat}
    (hw : Op.withdraw a r L ∈ calls) :
    ∃ q < p, ∃ vu es wq, t.ixs[q]? = some (.advance vu es) ∧
      (∀ r < q, ∀ vu' es', t.ixs[r]? ≠ some (.advance vu' es')) ∧
      execFromL E C fix t.slot t.message t.ixs 0 (t.ixs.take q) w = .ok wq ∧ t.slot ≤ vu ∧
      ∃ pre e post, es = pre ++ e :: post ∧ (∀ x ∈ pre, x.vector ≠ a) ∧ e.vector = a ∧
        ∃ v, wq.st.acct a = .vector v ∧
          ((e.nonceAcct = none ∧
              C.verify v.scheme v.key (signed (digestOf C t.message v.nonce a e.nextKey)) e.sig
                = true) ∨
           (∃ na n, e.nonceAcct = some na ∧ wq.st.acct na = .nonce n ∧ n.vector = a ∧
              n.created < t.slot ∧
              C.verify v.scheme v.key
                (signed (digestOf C t.message (signedNonce C n.nonce v.nonce) a e.nextKey)) e.sig
                = true)) := by
  have ha : a ∈ signers := by
    unfold execTxL at h
    split at h
    · rename_i wEnd hEnd
      obtain ⟨w₀, w₁, -, hpt⟩ := execFromL_ok_at hEnd p _ hp
      simp only [execLIx] at hpt
      split at hpt
      · obtain ⟨_, _, hop⟩ := foldlM_runOp_mem hpt hw
        exact runOp_withdraw_signer hop
      · cases hpt
    · cases h
  exact passthroughL_requires_signature h hp ha

/-- **A committed `Close` of a vector, or of one of its nonce accounts, needs the vector's key**
    (close.rs:51-53, passthrough.rs:142-176): `withdraw_requires_signature` for a `Close` call. -/
theorem close_requires_signature {t : Tx} {w w' : World} (h : execTxL E C fix t w = .ok w')
    {p : Nat} {signers : List Bytes} {calls : List Op}
    (hp : t.ixs[p]? = some (.passthrough signers calls)) {a r : Bytes} {no : Option Bytes}
    (hc : Op.close a r no ∈ calls) :
    ∃ q < p, ∃ vu es wq, t.ixs[q]? = some (.advance vu es) ∧
      (∀ r < q, ∀ vu' es', t.ixs[r]? ≠ some (.advance vu' es')) ∧
      execFromL E C fix t.slot t.message t.ixs 0 (t.ixs.take q) w = .ok wq ∧ t.slot ≤ vu ∧
      ∃ pre e post, es = pre ++ e :: post ∧ (∀ x ∈ pre, x.vector ≠ a) ∧ e.vector = a ∧
        ∃ v, wq.st.acct a = .vector v ∧
          ((e.nonceAcct = none ∧
              C.verify v.scheme v.key (signed (digestOf C t.message v.nonce a e.nextKey)) e.sig
                = true) ∨
           (∃ na n, e.nonceAcct = some na ∧ wq.st.acct na = .nonce n ∧ n.vector = a ∧
              n.created < t.slot ∧
              C.verify v.scheme v.key
                (signed (digestOf C t.message (signedNonce C n.nonce v.nonce) a e.nextKey)) e.sig
                = true)) := by
  have ha : a ∈ signers := by
    unfold execTxL at h
    split at h
    · rename_i wEnd hEnd
      obtain ⟨w₀, w₁, -, hpt⟩ := execFromL_ok_at hEnd p _ hp
      simp only [execLIx] at hpt
      split at hpt
      · obtain ⟨_, _, hop⟩ := foldlM_runOp_mem hpt hc
        exact runOp_close_signer hop
      · cases hpt
    · cases h
  exact passthroughL_requires_signature h hp ha

end Authorization


/-! ## Runs -/

section Runs

variable {E : Env} {C : Crypto} {fix : Bool}

theorem stepTx_cases (w : World) (t : Tx) :
    stepTx E C fix w t = w ∨ execTxL E C fix t w = .ok (stepTx E C fix w t) := by
  unfold stepTx
  split
  · rename_i w' h
    first | exact .inr h | exact .inr rfl | exact .inr (by rw [h])
  · exact .inl rfl

theorem sweep_swept (w : World) : Swept (sweep w) := by
  intro b hb
  have hb' : w.lamports b = 0 := hb
  show (if w.lamports b = 0 then .other else w.st.acct b) = .other
  simp [hb']

theorem execTxL_swept {t : Tx} {w w' : World} (h : execTxL E C fix t w = .ok w') : Swept w' := by
  unfold execTxL at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    exact sweep_swept _
  · simp at h

theorem stepTx_swept {w : World} {t : Tx} (hw : Swept w) : Swept (stepTx E C fix w t) := by
  rcases stepTx_cases (E := E) (C := C) (fix := fix) w t with h | h
  · rw [h]; exact hw
  · exact execTxL_swept h

theorem stateAt_swept {w₀ : World} {txs : Nat → Tx} (hw : Swept w₀) :
    ∀ k, Swept (stateAt E C fix w₀ txs k)
  | 0 => hw
  | k + 1 => stepTx_swept (stateAt_swept hw k)

theorem Swept.pos {w : World} (hw : Swept w) {b : Bytes} (h : w.st.acct b ≠ .other) :
    0 < w.lamports b :=
  Nat.pos_of_ne_zero fun h0 => h (hw b h0)

variable {w₀ : World} {txs : Nat → Tx}

theorem step_same {k : Nat} {b : Bytes} (hb : (stateAt E C fix w₀ txs k).st.acct b ≠ .other) :
    (stateAt E C fix w₀ txs (k + 1)).st.acct b = .other ∨
      Same ((stateAt E C fix w₀ txs k).st.acct b) ((stateAt E C fix w₀ txs (k + 1)).st.acct b) := by
  show (stepTx E C fix _ (txs k)).st.acct b = .other ∨ Same _ ((stepTx E C fix _ (txs k)).st.acct b)
  rcases stepTx_cases (E := E) (C := C) (fix := fix) (stateAt E C fix w₀ txs k) (txs k) with h | h
  · rw [h]; exact .inr (Same.refl _)
  · exact execTxL_same h hb

theorem step_fresh {k : Nat} {b : Bytes} (hb : (stateAt E C fix w₀ txs k).st.acct b = .other) :
    Fresh (txs k).slot ((stateAt E C fix w₀ txs (k + 1)).st.acct b) := by
  show Fresh (txs k).slot ((stepTx E C fix _ (txs k)).st.acct b)
  rcases stepTx_cases (E := E) (C := C) (fix := fix) (stateAt E C fix w₀ txs k) (txs k) with h | h
  · rw [h, hb]; exact .inl rfl
  · exact execTxL_fresh h hb

/-- **A vector that appears is created in that transaction's slot.** -/
theorem step_created {k : Nat} {a : Bytes} {v : VectorAcct}
    (hk : ∀ v, (stateAt E C fix w₀ txs k).st.acct a ≠ .vector v)
    (hk' : (stateAt E C fix w₀ txs (k + 1)).st.acct a = .vector v) : v.created = (txs k).slot := by
  cases hx : (stateAt E C fix w₀ txs k).st.acct a with
  | vector v₀ => exact absurd hx (hk v₀)
  | nonce n =>
    rcases step_same (k := k) (b := a) (by rw [hx]; simp) with h | h
    · rw [hk'] at h; cases h
    · rw [hx, hk'] at h; simp [Same] at h
  | other =>
    have h := step_fresh (k := k) (b := a) hx
    rw [hk'] at h
    rcases h with h | ⟨v', h, hc⟩ | ⟨n, h, _⟩
    · cases h
    · cases h; exact hc
    · cases h

/-- **A nonce account that appears is created in that transaction's slot.** -/
theorem step_created_nonce {k : Nat} {na : Bytes} {n : NonceAcct}
    (hk : ∀ n, (stateAt E C fix w₀ txs k).st.acct na ≠ .nonce n)
    (hk' : (stateAt E C fix w₀ txs (k + 1)).st.acct na = .nonce n) : n.created = (txs k).slot := by
  cases hx : (stateAt E C fix w₀ txs k).st.acct na with
  | nonce n₀ => exact absurd hx (hk n₀)
  | vector v =>
    rcases step_same (k := k) (b := na) (by rw [hx]; simp) with h | h
    · rw [hk'] at h; cases h
    · rw [hx, hk'] at h; simp [Same] at h
  | other =>
    have h := step_fresh (k := k) (b := na) hx
    rw [hk'] at h
    rcases h with h | ⟨v', h, _⟩ | ⟨n', h, hc⟩
    · cases h
    · cases h
    · cases h; exact hc

end Runs


/-! ## The fix: every life of a vector address starts in a later slot -/

section Fix

variable {E : Env} {C : Crypto} {w₀ : World} {txs : Nat → Tx}

theorem step_fix_removal (hw : Swept w₀) {k : Nat} {a : Bytes} {v : VectorAcct}
    (hv : (stateAt E C true w₀ txs k).st.acct a = .vector v)
    (hgone : (stateAt E C true w₀ txs (k + 1)).st.acct a = .other) :
    v.created < (txs k).slot := by
  have hgone' : (stepTx E C true (stateAt E C true w₀ txs k) (txs k)).st.acct a = .other := hgone
  rcases stepTx_cases (E := E) (C := C) (fix := true) (stateAt E C true w₀ txs k) (txs k)
    with h | h
  · rw [h, hv] at hgone'; cases hgone'
  · exact execTxL_fix_removal h hv ((stateAt_swept hw k).pos (by rw [hv]; simp)) hgone'

/-- **With the fix, a vector is never gone in its creation slot.** Say transaction `p` creates
    the vector at `a` (none before it, one after). If at some later point `q` the address holds
    no vector, transaction `q` runs in a later slot than `p`: the transaction that removed the
    vector ran in a later slot (`Close` and the fixed `Withdraw` refuse earlier), and slots never
    go back. Assumes transaction slots never decrease, and a start where every program account
    holds lamports (as after any transaction). -/
theorem fixed_removed_later_slot (hw : Swept w₀)
    (hmono : ∀ i j, i ≤ j → (txs i).slot ≤ (txs j).slot) {a : Bytes} {p q : Nat}
    (hp : ∀ v, (stateAt E C true w₀ txs p).st.acct a ≠ .vector v)
    (hp' : ∃ v, (stateAt E C true w₀ txs (p + 1)).st.acct a = .vector v)
    (hpq : p < q) (hq : ∀ v, (stateAt E C true w₀ txs q).st.acct a ≠ .vector v) :
    (txs p).slot < (txs q).slot := by
  -- From `p + 1` on, the life `p` began goes on, or it ended in a slot later than `p`'s.
  have key : ∀ k, (∃ v, (stateAt E C true w₀ txs (p + 1 + k)).st.acct a = .vector v ∧
      v.created = (txs p).slot) ∨ (∃ r, r < p + 1 + k ∧ (txs p).slot < (txs r).slot) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨v, hv⟩ := hp'
      exact .inl ⟨v, hv, step_created hp hv⟩
    | succ k ih =>
      have e : p + 1 + (k + 1) = p + 1 + k + 1 := by omega
      rw [e]
      rcases ih with ⟨v, hv, hc⟩ | ⟨r, hr, hlt⟩
      · rcases step_same (k := p + 1 + k) (b := a) (by rw [hv]; simp) with h | h
        · exact .inr ⟨p + 1 + k, by omega, by rw [← hc]; exact step_fix_removal hw hv h⟩
        · rw [hv] at h
          cases hx : (stateAt E C true w₀ txs (p + 1 + k + 1)).st.acct a with
          | vector v' => rw [hx] at h; exact .inl ⟨v', rfl, h.2.trans hc⟩
          | _ => rw [hx] at h; simp [Same] at h
      · exact .inr ⟨r, by omega, hlt⟩
  obtain ⟨k, rfl⟩ : ∃ k, q = p + 1 + k := ⟨q - (p + 1), by omega⟩
  rcases key k with ⟨v, hv, _⟩ | ⟨r, hr, hlt⟩
  · exact absurd hv (hq v)
  · exact Nat.lt_of_lt_of_le hlt (hmono r (p + 1 + k) (by omega))

/-- **With the fix, every re-creation of an address happens in a later slot than its previous
    creation.** If transactions `p < q` both create a vector at `a` (none before, one after),
    each vector records its transaction's slot as its creation slot, and the second slot is
    later. -/
theorem fixed_recreation_later_slot (hw : Swept w₀)
    (hmono : ∀ i j, i ≤ j → (txs i).slot ≤ (txs j).slot) {a : Bytes} {p q : Nat} (hpq : p < q)
    {v v' : VectorAcct}
    (hp : ∀ v, (stateAt E C true w₀ txs p).st.acct a ≠ .vector v)
    (hp' : (stateAt E C true w₀ txs (p + 1)).st.acct a = .vector v)
    (hq : ∀ v, (stateAt E C true w₀ txs q).st.acct a ≠ .vector v)
    (hq' : (stateAt E C true w₀ txs (q + 1)).st.acct a = .vector v') :
    v.created = (txs p).slot ∧ v'.created = (txs q).slot ∧ v.created < v'.created := by
  have h₁ := step_created hp hp'
  have h₂ := step_created hq hq'
  exact ⟨h₁, h₂, by rw [h₁, h₂]; exact fixed_removed_later_slot hw hmono hp ⟨v, hp'⟩ hpq hq⟩

/-- **…so with the fix its creation input differs from every earlier life's.** A vector's first
    nonce hashes `seed ‖ latest slot-hash entry` (initialize.rs:93, 166), the entry of its
    creation slot `created`. For the two vectors of `fixed_recreation_later_slot`, the two inputs
    differ whatever the seeds, the actual seeds `SHA256(key)` included (`fixed_first_nonces_differ`
    states it for them). This assumes that the two creation slots, when they differ, have
    different newest SlotHashes entries (`hentry`, about those two slots only). During slot `s`
    the newest entry is the parent's `(parent slot, parent hash)`: Agave updates SlotHashes
    before the slot's transactions (solana-runtime 2.3.13 bank.rs:1440-1446) and adds
    `(parent_slot, parent_hash)` (bank.rs:2283-2295). So the assumption holds along one fork,
    where distinct slots have distinct parents; two sibling slots on different forks share an
    entry. (It cannot be assumed of all slots at once: `E.entry` gives every slot 40 bytes
    (`Env.entry40`), so it is injective on no infinite set of slots.) -/
theorem fixed_creation_inputs_differ (hw : Swept w₀)
    (hmono : ∀ i j, i ≤ j → (txs i).slot ≤ (txs j).slot) {a : Bytes} {p q : Nat} (hpq : p < q)
    (hentry : E.entry (txs p).slot = E.entry (txs q).slot → (txs p).slot = (txs q).slot)
    {v v' : VectorAcct}
    (hp : ∀ v, (stateAt E C true w₀ txs p).st.acct a ≠ .vector v)
    (hp' : (stateAt E C true w₀ txs (p + 1)).st.acct a = .vector v)
    (hq : ∀ v, (stateAt E C true w₀ txs q).st.acct a ≠ .vector v)
    (hq' : (stateAt E C true w₀ txs (q + 1)).st.acct a = .vector v') :
    ∀ seed seed' : Bytes, seed ++ E.entry v.created ≠ seed' ++ E.entry v'.created := by
  intro seed seed' h
  obtain ⟨h₁, h₂, hlt⟩ := fixed_recreation_later_slot hw hmono hpq hp hp' hq hq'
  have := (List.append_inj' h (by rw [E.entry40, E.entry40])).2
  rw [h₁, h₂] at this hlt
  exact Nat.ne_of_lt hlt (hentry this)

/-- A vector's first nonce is the hash of a 72-byte creation input, `SHA256(key) ‖ entry`
    (initialize.rs:93, 166), when SHA-256 outputs 32 bytes: the shape `Chain.lean`'s chains start
    from (`Shape.init72`). -/
theorem length_creation_input (hH : ∀ x, (C.hash x).length = 32) (slot : Nat) (key : Bytes) :
    (C.hash key ++ E.entry slot).length = 72 := by
  simp only [List.length_append, hH, E.entry40]

/-- **With the fix, two lives of an address start from different first nonces.** Take two
    transactions `p < q`, each finding no vector at `a` and leaving there exactly the account
    `Initialize` writes, `newVector E C (txs p).slot sch key` and
    `newVector E C (txs q).slot sch' key'` (as a transaction of one `Initialize` does,
    `execTxL_initialize`; a transaction that also advances the new vector is not covered). With
    the fix, slots that never decrease, a swept start, and different newest SlotHashes entries for
    the two creation slots if they differ (`hentry`, see `fixed_creation_inputs_differ`), their
    actual creation inputs
    `SHA256(key) ‖ entry(slot)` differ; with `NoCollisionOn` over those two inputs, their first
    nonces differ too. `fixed_lives_never_share_a_nonce` extends this to every nonce of the two
    lives. -/
theorem fixed_first_nonces_differ (hw : Swept w₀)
    (hmono : ∀ i j, i ≤ j → (txs i).slot ≤ (txs j).slot) {a key key' : Bytes} {sch sch' : Scheme}
    {p q : Nat} (hpq : p < q)
    (hentry : E.entry (txs p).slot = E.entry (txs q).slot → (txs p).slot = (txs q).slot)
    (hp : ∀ v, (stateAt E C true w₀ txs p).st.acct a ≠ .vector v)
    (hp' : (stateAt E C true w₀ txs (p + 1)).st.acct a =
      .vector (newVector E C (txs p).slot sch key))
    (hq : ∀ v, (stateAt E C true w₀ txs q).st.acct a ≠ .vector v)
    (hq' : (stateAt E C true w₀ txs (q + 1)).st.acct a =
      .vector (newVector E C (txs q).slot sch' key')) :
    C.hash key ++ E.entry (txs p).slot ≠ C.hash key' ++ E.entry (txs q).slot ∧
      (NoCollisionOn C.hash [C.hash key ++ E.entry (txs p).slot,
          C.hash key' ++ E.entry (txs q).slot] →
        firstNonce E C (txs p).slot key ≠ firstNonce E C (txs q).slot key') := by
  have hne := fixed_creation_inputs_differ hw hmono hpq hentry hp hp' hq hq' (C.hash key)
    (C.hash key')
  simp only [newVector] at hne
  refine ⟨hne, fun hnc heq => hne ?_⟩
  exact hnc _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self) heq

end Fix

/-! ## Nonce accounts, in the program as it is -/

section Nonce

variable {E : Env} {C : Crypto} {fix : Bool} {w₀ : World} {txs : Nat → Tx}

theorem step_nonce_removal (hw : Swept w₀) {k : Nat} {na : Bytes} {n : NonceAcct}
    (hn : (stateAt E C fix w₀ txs k).st.acct na = .nonce n)
    (hgone : (stateAt E C fix w₀ txs (k + 1)).st.acct na = .other) :
    n.created < (txs k).slot := by
  have hgone' : (stepTx E C fix (stateAt E C fix w₀ txs k) (txs k)).st.acct na = .other := hgone
  rcases stepTx_cases (E := E) (C := C) (fix := fix) (stateAt E C fix w₀ txs k) (txs k)
    with h | h
  · rw [h, hn] at hgone'; cases hgone'
  · exact execTxL_nonce_removal h hn ((stateAt_swept hw k).pos (by rw [hn]; simp)) hgone'

/-- **A nonce account is never gone in its creation slot**, in the program as it is (either
    program: `fix` changes only `Withdraw`, which never takes a nonce account's lamports). -/
theorem nonce_removed_later_slot (hw : Swept w₀)
    (hmono : ∀ i j, i ≤ j → (txs i).slot ≤ (txs j).slot) {na : Bytes} {p q : Nat}
    (hp : ∀ n, (stateAt E C fix w₀ txs p).st.acct na ≠ .nonce n)
    (hp' : ∃ n, (stateAt E C fix w₀ txs (p + 1)).st.acct na = .nonce n)
    (hpq : p < q) (hq : ∀ n, (stateAt E C fix w₀ txs q).st.acct na ≠ .nonce n) :
    (txs p).slot < (txs q).slot := by
  have key : ∀ k, (∃ n, (stateAt E C fix w₀ txs (p + 1 + k)).st.acct na = .nonce n ∧
      n.created = (txs p).slot) ∨ (∃ r, r < p + 1 + k ∧ (txs p).slot < (txs r).slot) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨n, hn⟩ := hp'
      exact .inl ⟨n, hn, step_created_nonce hp hn⟩
    | succ k ih =>
      have e : p + 1 + (k + 1) = p + 1 + k + 1 := by omega
      rw [e]
      rcases ih with ⟨n, hn, hc⟩ | ⟨r, hr, hlt⟩
      · rcases step_same (k := p + 1 + k) (b := na) (by rw [hn]; simp) with h | h
        · exact .inr ⟨p + 1 + k, by omega, by rw [← hc]; exact step_nonce_removal hw hn h⟩
        · rw [hn] at h
          cases hx : (stateAt E C fix w₀ txs (p + 1 + k + 1)).st.acct na with
          | nonce n' => rw [hx] at h; exact .inl ⟨n', rfl, h.2.trans hc⟩
          | _ => rw [hx] at h; simp [Same] at h
      · exact .inr ⟨r, by omega, hlt⟩
  obtain ⟨k, rfl⟩ : ∃ k, q = p + 1 + k := ⟨q - (p + 1), by omega⟩
  rcases key k with ⟨n, hn, _⟩ | ⟨r, hr, hlt⟩
  · exact absurd hn (hq n)
  · exact Nat.lt_of_lt_of_le hlt (hmono r (p + 1 + k) (by omega))

/-- **Every re-creation of a nonce account happens in a later slot than its previous creation**,
    in the program as it is. -/
theorem nonce_recreation_later_slot (hw : Swept w₀)
    (hmono : ∀ i j, i ≤ j → (txs i).slot ≤ (txs j).slot) {na : Bytes} {p q : Nat} (hpq : p < q)
    {n n' : NonceAcct}
    (hp : ∀ n, (stateAt E C fix w₀ txs p).st.acct na ≠ .nonce n)
    (hp' : (stateAt E C fix w₀ txs (p + 1)).st.acct na = .nonce n)
    (hq : ∀ n, (stateAt E C fix w₀ txs q).st.acct na ≠ .nonce n)
    (hq' : (stateAt E C fix w₀ txs (q + 1)).st.acct na = .nonce n') :
    n.created = (txs p).slot ∧ n'.created = (txs q).slot ∧ n.created < n'.created := by
  have h₁ := step_created_nonce hp hp'
  have h₂ := step_created_nonce hq hq'
  exact ⟨h₁, h₂, by rw [h₁, h₂]; exact nonce_removed_later_slot hw hmono hp ⟨n, hp'⟩ hpq hq⟩

/-- **…so a re-created nonce account's creation input differs from every earlier life's**: its
    first nonce hashes `"nonce" ‖ address ‖ latest slot-hash entry` (state.rs:178-185), and the
    entries of the two creation slots differ when the slots do (`hentry`, as in
    `fixed_creation_inputs_differ`: true along one fork). -/
theorem nonce_creation_inputs_differ (hw : Swept w₀)
    (hmono : ∀ i j, i ≤ j → (txs i).slot ≤ (txs j).slot) {na : Bytes} {p q : Nat} (hpq : p < q)
    (hentry : E.entry (txs p).slot = E.entry (txs q).slot → (txs p).slot = (txs q).slot)
    {n n' : NonceAcct}
    (hp : ∀ n, (stateAt E C fix w₀ txs p).st.acct na ≠ .nonce n)
    (hp' : (stateAt E C fix w₀ txs (p + 1)).st.acct na = .nonce n)
    (hq : ∀ n, (stateAt E C fix w₀ txs q).st.acct na ≠ .nonce n)
    (hq' : (stateAt E C fix w₀ txs (q + 1)).st.acct na = .nonce n') :
    naGenesis na (E.entry n.created) ≠ naGenesis na (E.entry n'.created) := by
  intro h
  obtain ⟨h₁, h₂, hlt⟩ := nonce_recreation_later_slot hw hmono hpq hp hp' hq hq'
  have := (naGenesis_inj rfl h).2
  rw [h₁, h₂] at this hlt
  exact Nat.ne_of_lt hlt (hentry this)

/-- **…and, with no collision between the two creation inputs, a different first nonce.** For the
    two nonce accounts of `nonce_creation_inputs_differ`, the first nonces `InitializeNonce` writes
    for their creation slots (`newNonce`, state.rs:178-185) differ, given `NoCollisionOn` over
    the two inputs `naGenesis na (entry created)`. A nonce account keeps that first nonce through
    its creation slot, since `Advance` refuses it there (state.rs:212-214). -/
theorem nonce_first_nonces_differ (hw : Swept w₀)
    (hmono : ∀ i j, i ≤ j → (txs i).slot ≤ (txs j).slot) {na : Bytes} {p q : Nat} (hpq : p < q)
    (hentry : E.entry (txs p).slot = E.entry (txs q).slot → (txs p).slot = (txs q).slot)
    {n n' : NonceAcct}
    (hp : ∀ n, (stateAt E C fix w₀ txs p).st.acct na ≠ .nonce n)
    (hp' : (stateAt E C fix w₀ txs (p + 1)).st.acct na = .nonce n)
    (hq : ∀ n, (stateAt E C fix w₀ txs q).st.acct na ≠ .nonce n)
    (hq' : (stateAt E C fix w₀ txs (q + 1)).st.acct na = .nonce n')
    (hnc : NoCollisionOn C.hash [naGenesis na (E.entry n.created),
      naGenesis na (E.entry n'.created)]) :
    firstNonceAcct E C n.created na ≠ firstNonceAcct E C n'.created na := fun heq =>
  nonce_creation_inputs_differ hw hmono hpq hentry hp hp' hq hq'
    (hnc _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self) heq)

end Nonce

/-! ## `KeyRotates`: Winternitz and XMSS vectors stay, and have no nonce accounts -/

section KeyRotates

variable {E : Env} {C : Crypto} {fix : Bool} {slot : Nat} {signers : List Bytes}

/-- `InitializeNonce` refuses a Winternitz or XMSS vector (initialize_nonce.rs:58-60). -/
theorem initializeNonce_keyRotates {w : World} {na vec : Bytes} {v : VectorAcct}
    (hna : w.st.acct na = .other) (hv : w.st.acct vec = .vector v)
    (hrot : v.scheme.rotates = true) :
    runOp E C fix slot signers w (.initializeNonce na vec) = .error .keyRotates := by
  simp [runOp, hna, hv, hrot]

/-- `Close` refuses a Winternitz or XMSS vector past its creation slot (close.rs:74-77). (In its
    creation slot it refuses every vector: `close_freshVector`.) -/
theorem close_keyRotates {w : World} {vec recv : Bytes} {v : VectorAcct} (hsig : vec ∈ signers)
    (hv : w.st.acct vec = .vector v) (hfresh : v.created < slot)
    (hrot : v.scheme.rotates = true) :
    runOp E C fix slot signers w (.close vec recv none) = .error .keyRotates := by
  simp [runOp, hsig, hv, hrot, Nat.not_le.mpr hfresh]

/-- `Withdraw` refuses to empty a Winternitz or XMSS vector (withdraw.rs:76-78). -/
theorem withdraw_all_keyRotates {w : World} {vec recv : Bytes} {v : VectorAcct}
    (hsig : vec ∈ signers) (hv : w.st.acct vec = .vector v) (hrot : v.scheme.rotates = true) :
    runOp E C fix slot signers w (.withdraw vec recv (w.lamports vec)) = .error .keyRotates := by
  simp [runOp, hsig, hv, hrot]

variable {w₀ : World} {txs : Nat → Tx}

/-- **A Winternitz or XMSS vector is never removed**, in the program as it is: once an address
    holds one, it holds a vector of that scheme in every later state of the run. (Removed, it
    could be created again at its first key, which has signed: close.rs:74-76, Readme.md:127.)
    Assumes a start where every program account holds lamports, as after any transaction. -/
theorem rotating_vector_never_removed (hw : Swept w₀) {a : Bytes} {k : Nat} {v : VectorAcct}
    (hv : (stateAt E C fix w₀ txs k).st.acct a = .vector v) (hrot : v.scheme.rotates = true) :
    ∀ j, k ≤ j → ∃ v', (stateAt E C fix w₀ txs j).st.acct a = .vector v' ∧ v'.scheme = v.scheme := by
  intro j hj
  obtain ⟨d, rfl⟩ : ∃ d, j = k + d := ⟨j - k, by omega⟩
  clear hj
  induction d with
  | zero => exact ⟨v, hv, rfl⟩
  | succ d ih =>
    obtain ⟨v', hv', hs⟩ := ih
    show ∃ v'', (stepTx E C fix (stateAt E C fix w₀ txs (k + d)) (txs (k + d))).st.acct a =
      .vector v'' ∧ v''.scheme = v.scheme
    rcases stepTx_cases (E := E) (C := C) (fix := fix) (stateAt E C fix w₀ txs (k + d))
      (txs (k + d)) with h | h
    · rw [h]; exact ⟨v', hv', hs⟩
    · obtain ⟨v'', hv'', hs'⟩ := execTxL_rotating_stays h hv' (by rw [hs]; exact hrot)
        ((stateAt_swept hw (k + d)).pos (by rw [hv']; simp))
      exact ⟨v'', hv'', hs'.trans hs⟩

/-- The (scheme, seed) pair an instruction derives a vector address from. -/
def Op.initPairs (C : Crypto) : Op → List (Scheme × Bytes)
  | .initialize _ s key => [(s, C.hash key)]
  | _ => []

/-- Every (scheme, seed) pair the `Initialize` instructions of a transaction name, top level or
    inside a `Passthrough`. -/
def Tx.initPairs (C : Crypto) (t : Tx) : List (Scheme × Bytes) :=
  t.ixs.flatMap fun ix => ix.ops.flatMap (Op.initPairs C)

/-- A pair some `Initialize` instruction of the run names. -/
def InRun (C : Crypto) (txs : Nat → Tx) (x : Scheme × Bytes) : Prop :=
  ∃ i, x ∈ (txs i).initPairs C

/-- Every vector sits at the address of its own scheme and a seed, and every nonce account names
    the address of a fixed-key scheme and a seed, for pairs the run names. -/
def Bound (E : Env) (C : Crypto) (txs : Nat → Tx) (w : World) : Prop :=
  (∀ b v, w.st.acct b = .vector v → ∃ x, InRun C txs x ∧ x.1 = v.scheme ∧ b = E.vaddr x.1 x.2) ∧
  (∀ na n, w.st.acct na = .nonce n →
    ∃ x, InRun C txs x ∧ x.1.rotates = false ∧ n.vector = E.vaddr x.1 x.2)

theorem runOp_bound {w w' : World} {o : Op} (hq : ∀ x ∈ o.initPairs C, InRun C txs x)
    (hb : Bound E C txs w) (h : runOp E C fix slot signers w o = .ok w') : Bound E C txs w' := by
  obtain ⟨hv, hn⟩ := hb
  constructor
  · intro b v hbv
    rcases runOp_acct h b with heq | ⟨_, ⟨s, key, ho, hba, hnew⟩ | ⟨vec, v₀, _, _, _, hnew⟩⟩
    · rw [heq] at hbv; exact hv b v hbv
    · rw [hnew] at hbv; cases hbv
      exact ⟨(s, C.hash key), hq _ (by rw [ho]; simp [Op.initPairs]), rfl, hba⟩
    · rw [hnew] at hbv; cases hbv
  · intro na n hna
    rcases runOp_acct h na with heq | ⟨_, ⟨s, key, _, _, hnew⟩ | ⟨vec, v₀, _, hvec, hrot, hnew⟩⟩
    · rw [heq] at hna; exact hn na n hna
    · rw [hnew] at hna; cases hna
    · rw [hnew] at hna; cases hna
      obtain ⟨x, hx, hxs, hxa⟩ := hv vec v₀ hvec
      exact ⟨x, hx, by rw [hxs]; exact hrot, hxa⟩

theorem advance_bound {w : World} {st' : State} {vu : Nat} {m : Bytes} {es : List Entry}
    (hb : Bound E C txs w) (h : advance C slot vu m es w.st = .ok st') :
    Bound E C txs ⟨st', w.lamports⟩ := by
  obtain ⟨hv, hn⟩ := hb
  constructor
  · intro b v' hbv
    have hs := advance_same h b
    rw [show st'.acct b = .vector v' from hbv] at hs
    cases hx : w.st.acct b with
    | vector v =>
      rw [hx] at hs
      obtain ⟨x, hx1, hx2, hx3⟩ := hv b v hx
      exact ⟨x, hx1, hx2.trans hs.1.symm, hx3⟩
    | _ => rw [hx] at hs; simp [Same] at hs
  · intro na n' hna
    have hs := advance_same h na
    rw [show st'.acct na = .nonce n' from hna] at hs
    cases hx : w.st.acct na with
    | nonce n =>
      rw [hx] at hs
      obtain ⟨x, hx1, hx2, hx3⟩ := hn na n hx
      exact ⟨x, hx1, hx2, hs.1.trans hx3⟩
    | _ => rw [hx] at hs; simp [Same] at hs

theorem sweep_bound {w : World} (hb : Bound E C txs w) : Bound E C txs (sweep w) := by
  obtain ⟨hv, hn⟩ := hb
  constructor
  · intro b v hbv
    rw [sweep_acct] at hbv
    split at hbv
    · cases hbv
    · exact hv b v hbv
  · intro na n hna
    rw [sweep_acct] at hna
    split at hna
    · cases hna
    · exact hn na n hna

theorem stateAt_bound (hgen : ∀ b, w₀.st.acct b = .other) :
    ∀ k, Bound E C txs (stateAt E C fix w₀ txs k)
  | 0 => by
    refine ⟨fun b v h => ?_, fun na n h => ?_⟩
    · have h' : w₀.st.acct b = .vector v := h
      rw [hgen] at h'; cases h'
    · have h' : w₀.st.acct na = .nonce n := h
      rw [hgen] at h'; cases h'
  | k + 1 => by
    show Bound E C txs (stepTx E C fix (stateAt E C fix w₀ txs k) (txs k))
    rcases stepTx_cases (E := E) (C := C) (fix := fix) (stateAt E C fix w₀ txs k) (txs k)
      with h | h
    · rw [h]; exact stateAt_bound hgen k
    · obtain ⟨wEnd, _, hP, heq⟩ := execTxL_inv (P := Bound E C txs)
        (Q := fun o => ∀ x ∈ o.initPairs C, InRun C txs x)
        (fun signers w w' o hq hb hop => runOp_bound hq hb hop)
        (fun w st' vu es hb hadv => advance_bound hb hadv)
        (fun ix hix o ho x hx =>
          ⟨k, List.mem_flatMap.mpr ⟨ix, hix, List.mem_flatMap.mpr ⟨o, ho, hx⟩⟩⟩)
        h (stateAt_bound hgen k)
      rw [heq]
      exact sweep_bound hP

/-- **No nonce account ever names a Winternitz or XMSS vector.** `InitializeNonce` refuses one
    (initialize_nonce.rs:58-60, `initializeNonce_keyRotates`), and an address never changes
    scheme because the scheme is a seed of the address (initialize.rs:94-95, Readme.md:308;
    initialize_nonce.rs:56-57 relies on it). That last step is about the address derivation, so
    the statement assumes it: among the (scheme, seed) pairs this run's `Initialize`
    instructions name, no fixed-key pair and rotating pair derive the same address. That is
    collision resistance on those inputs only. For a run that starts with no program
    accounts. -/
theorem rotating_vector_has_no_nonce_account (hgen : ∀ b, w₀.st.acct b = .other)
    (hbind : ∀ x y, InRun C txs x → InRun C txs y → E.vaddr x.1 x.2 = E.vaddr y.1 y.2 →
      x.1.rotates = y.1.rotates)
    (k : Nat) {na : Bytes} {n : NonceAcct} {v : VectorAcct}
    (hn : (stateAt E C fix w₀ txs k).st.acct na = .nonce n)
    (hv : (stateAt E C fix w₀ txs k).st.acct n.vector = .vector v) :
    v.scheme.rotates = false := by
  obtain ⟨hvs, hns⟩ := stateAt_bound (fix := fix) hgen k
  obtain ⟨x, hx, hxs, hxa⟩ := hvs _ v hv
  obtain ⟨y, hy, hyr, hya⟩ := hns na n hn
  rw [← hxs, hbind x y hx hy (hxa.symm.trans hya), hyr]

end KeyRotates


/-! ## The defect: emptied and created again in one slot -/

section Defect

variable {E : Env} {C : Crypto} {fix : Bool}

/-- In its creation slot, `Close` refuses a vector (close.rs:71-73)… -/
theorem close_freshVector {slot : Nat} {signers : List Bytes} {w : World} {vec recv : Bytes}
    {v : VectorAcct} (hsig : vec ∈ signers) (hv : w.st.acct vec = .vector v)
    (hfresh : slot ≤ v.created) :
    runOp E C fix slot signers w (.close vec recv none) = .error .freshVector := by
  simp [runOp, hsig, hv, hfresh]

/-- …but `Withdraw` of every lamport empties a fixed-key vector all the same (withdraw.rs:70-88):
    it checks no creation slot. -/
theorem withdraw_all_fresh {slot : Nat} {signers : List Bytes} {w : World} {vec recv : Bytes}
    {v : VectorAcct} (hsig : vec ∈ signers) (hv : w.st.acct vec = .vector v)
    (hrot : v.scheme.rotates = false) (hrecv : recv ≠ vec) :
    runOp E C false slot signers w (.withdraw vec recv (w.lamports vec)) =
      .ok ⟨w.st, move w.lamports vec recv (w.lamports vec)⟩ := by
  simp [runOp, hsig, hv, hrot, hrecv]

/-- With the fix, it refuses in the creation slot as `Close` does. -/
theorem fixed_withdraw_all_freshVector {slot : Nat} {signers : List Bytes} {w : World}
    {vec recv : Bytes} {v : VectorAcct} (hsig : vec ∈ signers) (hv : w.st.acct vec = .vector v)
    (hrot : v.scheme.rotates = false) (hfresh : slot ≤ v.created) :
    runOp E C true slot signers w (.withdraw vec recv (w.lamports vec)) = .error .freshVector := by
  simp [runOp, hsig, hv, hrot, hfresh]

theorem execFromL_cons_ok {slot : Nat} {m : Bytes} {ixs : List LIx} {p : Nat} {ix : LIx}
    {rest : List LIx} {w w' : World}
    (h : execFromL E C fix slot m ixs p (ix :: rest) w = .ok w') :
    ∃ w₁, execLIx E C fix slot m ixs p w ix = .ok w₁ ∧
      execFromL E C fix slot m ixs (p + 1) rest w₁ = .ok w' := by
  simp only [execFromL] at h
  split at h
  · rename_i w₁ h₁
    exact ⟨w₁, h₁, h⟩
  · simp at h

theorem execFromL_append_ok {slot : Nat} {m : Bytes} {ixs : List LIx} :
    ∀ {xs ys : List LIx} {p : Nat} {w w' : World},
      execFromL E C fix slot m ixs p (xs ++ ys) w = .ok w' →
      ∃ w₁, execFromL E C fix slot m ixs p xs w = .ok w₁ ∧
        execFromL E C fix slot m ixs (p + xs.length) ys w₁ = .ok w'
  | [], ys, p, w, w', h => ⟨w, rfl, h⟩
  | x :: xs, ys, p, w, w', h => by
    obtain ⟨w₁, h₁, h₂⟩ := execFromL_cons_ok (ix := x) (rest := xs ++ ys) h
    obtain ⟨w₂, h₃, h₄⟩ := execFromL_append_ok h₂
    refine ⟨w₂, ?_, ?_⟩
    · simp only [execFromL, h₁]
      exact h₃
    · rw [show p + (x :: xs).length = p + 1 + xs.length by simp only [List.length_cons]; omega]
      exact h₄

/-- Top-level lifecycle instructions leave a vector account as it is. -/
theorem execFromL_ops_keep {slot : Nat} {m : Bytes} {ixs : List LIx} :
    ∀ {xs : List LIx} {p : Nat} {w w' : World}, (∀ ix ∈ xs, ∃ o, ix = .op o) →
      execFromL E C fix slot m ixs p xs w = .ok w' →
      ∀ {a : Bytes} {v : VectorAcct}, w.st.acct a = .vector v → w'.st.acct a = .vector v
  | [], p, w, w', _, h, a, v, hv => by
    simp only [execFromL, Except.ok.injEq] at h
    subst h
    exact hv
  | x :: xs, p, w, w', hx, h, a, v, hv => by
    obtain ⟨w₁, h₁, h₂⟩ := execFromL_cons_ok h
    obtain ⟨o, rfl⟩ := hx x List.mem_cons_self
    simp only [execLIx] at h₁
    have hv₁ : w₁.st.acct a = .vector v := by
      rcases runOp_acct h₁ a with heq | ⟨hother, _⟩
      · rw [heq]; exact hv
      · rw [hv] at hother; cases hother
    exact execFromL_ops_keep (fun ix hix => hx ix (List.mem_cons_of_mem _ hix)) h₂ hv₁

/-- Entries for other vectors leave a vector account as it is. -/
theorem foldlM_entries_keep {m : Bytes} {slot : Nat} {a : Bytes} :
    ∀ {es : List Entry} {st st' : State}, (∀ e ∈ es, e.vector ≠ a) →
      es.foldlM (advanceEntry C m slot) st = .ok st' →
      ∀ {v : VectorAcct}, st.acct a = .vector v → st'.acct a = .vector v
  | [], st, st', _, h, v, hv => by cases h; exact hv
  | e :: es, st, st', hne, h, v, hv => by
    rw [List.foldlM_cons] at h
    cases hf : advanceEntry C m slot st e with
    | error err => rw [hf] at h; cases h
    | ok s₁ =>
      rw [hf] at h
      have hs₁ : s₁.acct a = .vector v := by
        rw [advanceEntry_frame hf (Ne.symm (hne e List.mem_cons_self)) ?_]
        · exact hv
        · intro hna
          obtain ⟨n, hn⟩ := advanceEntry_nonceAcct_is hf hna
          rw [hv] at hn; cases hn
      exact foldlM_entries_keep (fun e' he' => hne e' (List.mem_cons_of_mem _ he')) h hs₁

theorem foldlM_entries_append_ok {m : Bytes} {slot : Nat} :
    ∀ {xs ys : List Entry} {st st' : State},
      (xs ++ ys).foldlM (advanceEntry C m slot) st = .ok st' →
      ∃ st₁, xs.foldlM (advanceEntry C m slot) st = .ok st₁ ∧
        ys.foldlM (advanceEntry C m slot) st₁ = .ok st'
  | [], ys, st, st', h => ⟨st, rfl, h⟩
  | x :: xs, ys, st, st', h => by
    rw [List.cons_append, List.foldlM_cons] at h
    cases hf : advanceEntry C m slot st x with
    | error err => rw [hf] at h; cases h
    | ok s₁ =>
      rw [hf] at h
      obtain ⟨st₁, h₁, h₂⟩ := foldlM_entries_append_ok h
      exact ⟨st₁, by rw [List.foldlM_cons, hf]; exact h₁, h₂⟩

theorem runOp_initialize_ok {slot : Nat} {signers : List Bytes} {w w' : World} {a key : Bytes}
    {sch : Scheme} (h : runOp E C fix slot signers w (.initialize a sch key) = .ok w') :
    w.st.acct a = .other ∧ w'.st.acct a = .vector (newVector E C slot sch key) ∧
      0 < w'.lamports a := by
  simp only [runOp] at h
  split at h
  · cases hx : w.st.acct a with
    | other =>
      simp only [hx, Except.ok.injEq] at h
      subst h
      refine ⟨rfl, acct_set_same _ _ _, ?_⟩
      dsimp only
      rw [setL_same]
      exact Nat.lt_of_lt_of_le (E.rent_pos sch) (Nat.le_max_right _ _)
    | vector _ => simp [hx] at h
    | nonce _ => simp [hx] at h
  · simp at h

/-- A committed transaction made of one `Initialize` found the address free, and leaves there
    the vector `Initialize` writes. -/
theorem execTxL_initialize {t : Tx} {w w' : World} {a key : Bytes} {sch : Scheme}
    (ht : t.ixs = [.op (.initialize a sch key)]) (h : execTxL E C fix t w = .ok w') :
    w.st.acct a = .other ∧ w'.st.acct a = .vector (newVector E C t.slot sch key) := by
  unfold execTxL at h
  split at h
  · rename_i wEnd hEnd
    simp only [Except.ok.injEq] at h
    subst h
    rw [ht] at hEnd
    obtain ⟨w₁, h₁, h₂⟩ := execFromL_cons_ok hEnd
    simp only [execFromL, Except.ok.injEq] at h₂
    subst h₂
    simp only [execLIx] at h₁
    obtain ⟨hfree, hnew, hpos⟩ := runOp_initialize_ok h₁
    refine ⟨hfree, ?_⟩
    rw [sweep_acct]
    split
    · omega
    · exact hnew
  · simp at h

variable {w₀ : World} {txs : Nat → Tx}

theorem stateAt_succ_of_ok {k : Nat} {w : World}
    (h : execTxL E C fix (txs k) (stateAt E C fix w₀ txs k) = .ok w) :
    stateAt E C fix w₀ txs (k + 1) = w := by
  show stepTx E C fix _ _ = w
  simp [stepTx, h]

/-- **The defect.** In the model of the program as it is (`fix = false`, f806f6c), within one
    slot `s`:

    1. transaction `p`: anyone runs `Initialize` for vector `a` (scheme `sch`, key `key`);
    2. transaction `p + 1`, `T`: the owner's transaction, committed. Its first `Advance` comes
       after only lifecycle instructions and lists `e` as its first entry for `a`, over `a`'s
       own nonce; and once `T` is done, `a` is gone;
    3. transaction `q`, later than `T` (`p + 1 < q`): anyone runs `Initialize` for `a` again,
       with the same scheme and key.

    Then:
    * one of `T`'s instructions is a `Withdraw` from `a` (without one, `a` could not be gone:
      `Close` refuses a vector in its creation slot, close.rs:71-73), and `a`'s key is fixed
      (a Winternitz or XMSS vector cannot be emptied, withdraw.rs:76-78);
    * after `q`, `a` is exactly the account `Initialize` wrote after `p`, first nonce
      `n₀ = SHA256(SHA256(key) ‖ entry s)` included;
    * the check `T`'s `Advance` made passed: the verifier accepted `e.sig`, for `a`'s key, over
      `"vector:" ‖ d` with `d = SHA256(m ‖ n₀ ‖ a ‖ e.nextKey)`; and `s` is within `T`'s
      `valid_until`;
    * on the re-created account the very same entry `e` (same message `m`, same next key,
      same signature) is accepted again, and sets `a`'s nonce to `d`: a replay.

    The only assumption about the verifier is the one the model makes everywhere: `C.verify` is
    a function, so it accepts again exactly what it accepted once. Nothing is assumed about the
    hash. That the replayed transaction's on-chain message is `m` again is outside this file (the
    message is a parameter): it holds when the same instructions are resubmitted and neither fee
    payer is an account of any of them, since the sysvar bytes are then the same
    (`Sysvar.preimage_feePayer_unlisted`, `Sysvar.advanceMessage_feePayer_unlisted`;
    advance.rs:146-166). An account that signs `T` and is listed by one of its instructions (an
    `Initialize` payer, a keypair authority) is a signer in those bytes, so a replay needs its
    signature too. (`p + 1 < q` is not used by the proof; it fixes the reading: with `q = p` the
    "again" would be the first acceptance itself.) -/
theorem withdraw_replay {s : Nat} {a key m m₁ m₃ : Bytes} {sch : Scheme} {p q : Nat}
    {pre rest : List LIx} {vu : Nat} {esPre esPost : List Entry} {e : Entry}
    (_hpq : p + 1 < q)
    (hp : txs p = ⟨s, m₁, [.op (.initialize a sch key)]⟩)
    (hpok : ∃ w, execTxL E C false (txs p) (stateAt E C false w₀ txs p) = .ok w)
    (hT : txs (p + 1) = ⟨s, m, pre ++ .advance vu (esPre ++ e :: esPost) :: rest⟩)
    (hTok : ∃ w, execTxL E C false (txs (p + 1)) (stateAt E C false w₀ txs (p + 1)) = .ok w)
    (hpre : ∀ ix ∈ pre, ∃ o, ix = .op o) (hesPre : ∀ e' ∈ esPre, e'.vector ≠ a)
    (hea : e.vector = a) (hno : e.nonceAcct = none)
    (hgone : (stateAt E C false w₀ txs (p + 2)).st.acct a = .other)
    (hq : txs q = ⟨s, m₃, [.op (.initialize a sch key)]⟩)
    (hqok : ∃ w, execTxL E C false (txs q) (stateAt E C false w₀ txs q) = .ok w) :
    (∃ ix ∈ (txs (p + 1)).ixs, ∃ r L, Op.withdraw a r L ∈ ix.ops) ∧
    sch.rotates = false ∧
    (stateAt E C false w₀ txs (p + 1)).st.acct a = .vector (newVector E C s sch key) ∧
    (stateAt E C false w₀ txs (q + 1)).st.acct a = .vector (newVector E C s sch key) ∧
    C.verify sch key (signed (digestOf C m (firstNonce E C s key) a e.nextKey)) e.sig = true ∧
    s ≤ vu ∧
    advanceEntry C m s (stateAt E C false w₀ txs (q + 1)).st e =
      .ok ((stateAt E C false w₀ txs (q + 1)).st.set a
        (.vector { newVector E C s sch key with
          nonce := digestOf C m (firstNonce E C s key) a e.nextKey })) := by
  -- 1. and 3.: each `Initialize` leaves the same account.
  obtain ⟨w₁, h₁⟩ := hpok
  have hs₁ := stateAt_succ_of_ok h₁
  have hv₁ := (execTxL_initialize (by rw [hp]) h₁).2
  rw [hp] at hv₁
  rw [← hs₁] at hv₁
  have hsw₁ : Swept (stateAt E C false w₀ txs (p + 1)) := hs₁ ▸ execTxL_swept h₁
  have hpos₁ := hsw₁.pos (b := a) (by rw [hv₁]; simp)
  obtain ⟨w₃, h₃⟩ := hqok
  have hs₃ := stateAt_succ_of_ok h₃
  have hv₃ := (execTxL_initialize (by rw [hq]) h₃).2
  rw [hq] at hv₃
  rw [← hs₃] at hv₃
  -- 2.: `T` removed `a`.
  obtain ⟨wT, hTx⟩ := hTok
  have hgoneT : wT.st.acct a = .other := by rw [← stateAt_succ_of_ok hTx]; exact hgone
  have hrot : sch.rotates = false := by
    cases hr : sch.rotates with
    | false => rfl
    | true =>
      obtain ⟨v', hv', _⟩ := execTxL_rotating_stays hTx hv₁ hr hpos₁
      rw [hgoneT] at hv'; cases hv'
  have hwd : ∃ ix ∈ (txs (p + 1)).ixs, ∃ r L, Op.withdraw a r L ∈ ix.ops := by
    refine Classical.byContradiction fun hcon => ?_
    have hlt := execTxL_removal hTx
      (fun ix hix o ho => .inr fun r L heq => hcon ⟨ix, hix, r, L, heq ▸ ho⟩) hv₁ hpos₁ hgoneT
    rw [hT] at hlt
    exact Nat.lt_irrefl _ hlt
  -- 2.: what `T`'s first `Advance` checked.
  have hTx' := hTx
  unfold execTxL at hTx'
  split at hTx'
  · rename_i wEnd hEnd
    rw [hT] at hEnd
    obtain ⟨w₂, hpre₂, hrest⟩ := execFromL_append_ok hEnd
    have hv₂ := execFromL_ops_keep hpre hpre₂ hv₁
    obtain ⟨w₄, hadv, _⟩ := execFromL_cons_ok hrest
    simp only [execLIx] at hadv
    split at hadv
    · rename_i st' hst'
      unfold advance at hst'
      split at hst'
      · simp at hst'
      · rename_i hvu
        split at hst'
        · simp at hst'
        · obtain ⟨st₁, hpre₁, hrest₁⟩ := foldlM_entries_append_ok hst'
          have hv₄ := foldlM_entries_keep hesPre hpre₁ hv₂
          rw [List.foldlM_cons] at hrest₁
          cases he : advanceEntry C m s st₁ e with
          | error err => rw [he] at hrest₁; cases hrest₁
          | ok st₂ =>
            obtain ⟨hlen, v', hsa, _⟩ := advanceEntry_own_spec he hno (by rw [hea]; exact hv₄)
            rw [hea] at hsa
            have hver := schemeAdvance_verify hsa
            have hv' : v' = newVector E C s sch key := schemeAdvance_fixed hrot hsa
            subst hv'
            refine ⟨hwd, hrot, hv₁, hv₃, hver, by omega, ?_⟩
            have := advanceEntry_own_of (C := C) (m := m) (slot := s) hno
              (by rw [hea]; exact hv₃) hlen (by rw [hea]; exact hsa)
            rw [hea] at this
            exact this
    · simp at hadv
  · simp at hTx'

/-- **…and a one-signer `Advance` is accepted again whole**: under `withdraw_replay`'s hypotheses
    (the re-creation `q` after `T`), on the re-created account `T`'s `Advance` instruction succeeds
    and sets `a`'s nonce to `d`. -/
theorem withdraw_replay_advance {s : Nat} {a key m m₁ m₃ : Bytes} {sch : Scheme} {p q : Nat}
    {pre rest : List LIx} {vu : Nat} {e : Entry} (hpq : p + 1 < q)
    (hp : txs p = ⟨s, m₁, [.op (.initialize a sch key)]⟩)
    (hpok : ∃ w, execTxL E C false (txs p) (stateAt E C false w₀ txs p) = .ok w)
    (hT : txs (p + 1) = ⟨s, m, pre ++ .advance vu [e] :: rest⟩)
    (hTok : ∃ w, execTxL E C false (txs (p + 1)) (stateAt E C false w₀ txs (p + 1)) = .ok w)
    (hpre : ∀ ix ∈ pre, ∃ o, ix = .op o) (hea : e.vector = a) (hno : e.nonceAcct = none)
    (hgone : (stateAt E C false w₀ txs (p + 2)).st.acct a = .other)
    (hq : txs q = ⟨s, m₃, [.op (.initialize a sch key)]⟩)
    (hqok : ∃ w, execTxL E C false (txs q) (stateAt E C false w₀ txs q) = .ok w) :
    advance C s vu m [e] (stateAt E C false w₀ txs (q + 1)).st =
      .ok ((stateAt E C false w₀ txs (q + 1)).st.set a
        (.vector { newVector E C s sch key with
          nonce := digestOf C m (firstNonce E C s key) a e.nextKey })) := by
  obtain ⟨_, _, _, _, _, hvu, hentry⟩ := withdraw_replay (esPre := []) (esPost := []) hpq hp hpok
    (by rw [hT]; rfl) hTok hpre (fun _ h => absurd h List.not_mem_nil) hea hno hgone hq hqok
  simp only [advance, Nat.not_lt.mpr hvu, List.isEmpty_cons, List.foldlM_cons, hentry,
    List.foldlM_nil]
  rfl

/-- A `Withdraw` that succeeds in the model pays an account other than its vector. The model
    refuses `Withdraw vec → vec` for every amount (`unbalanced`). The program reads both balances
    before writing either (withdraw.rs:71-85), so with one account listed twice it ends at
    `L + amt`, and the runtime refuses only when `amt > 0`: a zero-lamport withdrawal to itself
    succeeds there as a no-op. The model accepts strictly less, only for a step that changes
    nothing. -/
theorem runOp_withdraw_ok {slot : Nat} {signers : List Bytes} {w w' : World}
    {vec recv : Bytes} {amt : Nat}
    (h : runOp E C fix slot signers w (.withdraw vec recv amt) = .ok w') : recv ≠ vec := by
  intro heq
  subst heq
  simp only [runOp] at h
  repeat' split at h
  all_goals simp_all

/-- **The whole transaction lands again.** For the plainest such `T`, `[Advance [e],
    Passthrough [a] [Withdraw a → r, L]]`, under `withdraw_replay`'s hypotheses (the
    re-creation `q` after `T`): if the re-created vector holds `L` lamports again
    (whoever re-creates it can send them to its address first; `Initialize` funds only the
    shortfall, initialize.rs:126-144), the very same `T` commits again from that state, `a` is
    gone again, and `r` receives `L` again. So the replay can repeat, as long as the slot
    lasts. -/
theorem withdraw_replay_tx {s : Nat} {a key m m₁ m₃ r : Bytes} {sch : Scheme} {p q : Nat}
    {vu L : Nat} {e : Entry} (hpq : p + 1 < q)
    (hp : txs p = ⟨s, m₁, [.op (.initialize a sch key)]⟩)
    (hpok : ∃ w, execTxL E C false (txs p) (stateAt E C false w₀ txs p) = .ok w)
    (hT : txs (p + 1) = ⟨s, m, [.advance vu [e], .passthrough [a] [.withdraw a r L]]⟩)
    (hTok : ∃ w, execTxL E C false (txs (p + 1)) (stateAt E C false w₀ txs (p + 1)) = .ok w)
    (hea : e.vector = a) (hno : e.nonceAcct = none)
    (hgone : (stateAt E C false w₀ txs (p + 2)).st.acct a = .other)
    (hq : txs q = ⟨s, m₃, [.op (.initialize a sch key)]⟩)
    (hqok : ∃ w, execTxL E C false (txs q) (stateAt E C false w₀ txs q) = .ok w)
    (hL : (stateAt E C false w₀ txs (q + 1)).lamports a = L) :
    ∃ w', execTxL E C false (txs (p + 1)) (stateAt E C false w₀ txs (q + 1)) = .ok w' ∧
      w'.st.acct a = .other ∧
      w'.lamports r = (stateAt E C false w₀ txs (q + 1)).lamports r + L := by
  obtain ⟨_, hrot, _, _, _, _, _⟩ := withdraw_replay (pre := []) (esPre := []) (esPost := [])
    hpq hp hpok (by rw [hT]; rfl) hTok (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil) hea hno hgone hq hqok
  have hadv := withdraw_replay_advance (pre := []) hpq hp hpok (by rw [hT]; rfl) hTok
    (fun _ h => absurd h List.not_mem_nil) hea hno hgone hq hqok
  -- `r ≠ a`: otherwise `T`'s `Withdraw` would have failed the first time.
  have hra : r ≠ a := by
    obtain ⟨wT, hTx⟩ := hTok
    rw [hT] at hTx
    unfold execTxL at hTx
    split at hTx
    · rename_i wEnd hEnd
      obtain ⟨w₁, _, h₂⟩ := execFromL_cons_ok hEnd
      obtain ⟨w₂, h₃, _⟩ := execFromL_cons_ok h₂
      simp only [execLIx] at h₃
      split at h₃
      · simp only [List.foldlM_cons, List.foldlM_nil] at h₃
        cases hw : runOp E C false s [a] w₁ (.withdraw a r L) with
        | error err => rw [hw] at h₃; cases h₃
        | ok w₃ => exact runOp_withdraw_ok hw
      · simp at h₃
    · simp at hTx
  generalize stateAt E C false w₀ txs (q + 1) = S at hadv hL ⊢
  generalize hv : ({ newVector E C s sch key with
    nonce := digestOf C m (firstNonce E C s key) a e.nextKey } : VectorAcct) = v' at hadv
  have hrot' : v'.scheme.rotates = false := by rw [← hv]; exact hrot
  refine ⟨sweep ⟨S.st.set a (.vector v'), move S.lamports a r L⟩, ?_, ?_, ?_⟩
  · rw [hT]
    simp only [execTxL, execFromL, execLIx, hadv, List.take, firstAdvanceL, authorized]
    have hauth : (!([a] : List Bytes).isEmpty && decide (([a] : List Bytes).length ≤ 16) &&
        ([a] : List Bytes).all (fun b => isVec ((S.st.set a (.vector v')).acct b)) &&
        ([a] : List Bytes).all fun b => [e].any fun e' => decide (e'.vector = b)) = true := by
      simp [acct_set_same, isVec, hea]
    rw [hauth]
    simp only [ite_true, List.foldlM_cons, List.foldlM_nil]
    have hw : runOp E C false s [a] ⟨S.st.set a (.vector v'), S.lamports⟩ (.withdraw a r L) =
        .ok ⟨S.st.set a (.vector v'), move S.lamports a r L⟩ := by
      simp [runOp, acct_set_same, hrot', hL, hra]
    rw [hw]
    rfl
  · show (if move S.lamports a r L a = 0 then Acct.other else _) = Acct.other
    rw [move_src _ (Ne.symm hra), hL, Nat.sub_self]
    rfl
  · show move S.lamports a r L r = S.lamports r + L
    exact move_dst _ (Ne.symm hra)

/-- **With the fix, the attack's second step cannot happen.** Take, in the run of the fixed
    program from a swept start, a committed transaction `p` that is one `Initialize` of `a` in
    slot `s`, and a next transaction `p + 1` in the same slot. Whatever `p + 1` is, if it commits
    or fails, the address still holds an account of the program after it: the fixed `Withdraw`
    and `Close` refuse to empty a vector in its creation slot (`step_fix_removal`). So the
    owner's `T` of `withdraw_replay` cannot leave `a` gone, and `a` cannot be created again in
    that slot at its first nonce. -/
theorem fixed_no_withdraw_replay {w₀ : World} {txs : Nat → Tx} (hw : Swept w₀) {s : Nat}
    {a key m₁ : Bytes} {sch : Scheme} {p : Nat}
    (hp : txs p = ⟨s, m₁, [.op (.initialize a sch key)]⟩)
    (hpok : ∃ w, execTxL E C true (txs p) (stateAt E C true w₀ txs p) = .ok w)
    (hslot : (txs (p + 1)).slot = s) :
    (stateAt E C true w₀ txs (p + 2)).st.acct a ≠ .other := by
  intro hgone
  obtain ⟨w₁, h₁⟩ := hpok
  have hs₁ := stateAt_succ_of_ok h₁
  have hv₁ := (execTxL_initialize (by rw [hp]) h₁).2
  rw [hp] at hv₁
  rw [← hs₁] at hv₁
  have hlt := step_fix_removal hw hv₁ hgone
  rw [hslot] at hlt
  exact Nat.lt_irrefl _ hlt

end Defect


/-! ## A life of a vector address on its hash chain

Between its creation and its removal, a vector's own nonce moves only by its transactions'
`Advance` entries over it, as `Bridge.lean`'s `runSteps` moves it: the lifecycle instructions
leave an existing vector account as it is (`runOp_acct`), and a failed transaction changes
nothing. So a life follows `Chain.lean`'s `nonceAt` from its creation input, along the signer
steps of its committed transactions (`lifeSteps`), and with the fix two lives never share a
nonce (`fixed_lives_never_share_a_nonce`). -/

section Life

variable {E : Env} {C : Crypto} {fix : Bool}

/-- The signer steps of one top-level instruction of a transaction in slot `slot` with message
    `m`: an `Advance`'s entries, each with that slot and message (`Bridge.advanceSteps`); none for
    the other instructions. -/
def lixSteps (slot : Nat) (m : Bytes) : LIx → List SignerStep
  | .advance _ es => advanceSteps slot m es
  | _ => []

/-- The signer steps of a transaction: those of its `Advance`s, in order. -/
def Tx.steps (t : Tx) : List SignerStep := t.ixs.flatMap (lixSteps t.slot t.message)

theorem ownNonceAfter_append (H : Bytes → Bytes) (a n : Bytes) (r₁ r₂ : List SignerStep) :
    ownNonceAfter H a n (r₁ ++ r₂) = ownNonceAfter H a (ownNonceAfter H a n r₁) r₂ := by
  unfold ownNonceAfter
  rw [ownSteps_append, List.foldl_append]

/-- A lifecycle instruction leaves a vector account as it is. -/
theorem runOp_keeps_vector {slot : Nat} {signers : List Bytes} {w w' : World} {o : Op}
    {a : Bytes} {v : VectorAcct} (h : runOp E C fix slot signers w o = .ok w')
    (hv : w.st.acct a = .vector v) : w'.st.acct a = .vector v := by
  rcases runOp_acct h a with heq | ⟨hother, _⟩
  · rw [heq]; exact hv
  · rw [hv] at hother; cases hother

/-- **One transaction moves a vector's own nonce along its `Advance`s' signer steps.** A run of
    top-level instructions that succeeds from a world holding a vector account `v` at `a` ends
    with a vector account at `a` whose nonce is `ownNonceAfter C.hash a v.nonce` of the
    instructions' signer steps (`Bridge.ownNonceAfter`): each own-nonce entry for `a` installs
    `SHA256(message ‖ nonce ‖ a ‖ next key)`, and nothing else moves it. -/
theorem execFromL_own_nonce {slot : Nat} {m : Bytes} {ixs : List LIx} {a : Bytes} :
    ∀ {rest : List LIx} {k : Nat} {w w' : World} {v : VectorAcct},
      execFromL E C fix slot m ixs k rest w = .ok w' → w.st.acct a = .vector v →
      ∃ v', w'.st.acct a = .vector v' ∧
        v'.nonce = ownNonceAfter C.hash a v.nonce (rest.flatMap (lixSteps slot m))
  | [], _, w, w', v, h, hv => by
    simp only [execFromL, Except.ok.injEq] at h
    subst h
    exact ⟨v, hv, rfl⟩
  | ix :: rest, k, w, w', v, h, hv => by
    obtain ⟨w₁, h₁, h₂⟩ := execFromL_cons_ok h
    rw [List.flatMap_cons, ownNonceAfter_append]
    cases ix with
    | advance vu es =>
      simp only [execLIx] at h₁
      split at h₁
      · rename_i st' hst
        simp only [Except.ok.injEq] at h₁
        subst h₁
        obtain ⟨v₁, hv₁, hn₁⟩ := runSteps_own_nonce (advance_runSteps hst) hv
        obtain ⟨v', hv', hn'⟩ := execFromL_own_nonce h₂ hv₁
        exact ⟨v', hv', by rw [hn', hn₁]; rfl⟩
      · cases h₁
    | passthrough signers calls =>
      simp only [execLIx] at h₁
      split at h₁
      · have hv₁ : w₁.st.acct a = .vector v :=
          foldlM_runOp_inv (P := fun x => x.st.acct a = .vector v) (Q := fun _ => True)
            (fun _ _ o _ hx hop => runOp_keeps_vector hop hx) (fun _ _ => trivial) h₁ hv
        obtain ⟨v', hv', hn'⟩ := execFromL_own_nonce h₂ hv₁
        exact ⟨v', hv', by rw [hn']; rfl⟩
      · cases h₁
    | op o =>
      simp only [execLIx] at h₁
      obtain ⟨v', hv', hn'⟩ := execFromL_own_nonce h₂ (runOp_keeps_vector h₁ hv)
      exact ⟨v', hv', by rw [hn']; rfl⟩

/-- **…and so does a committed transaction**, when the vector is there at its start and at its
    end: its nonce at the end is `ownNonceAfter C.hash a v.nonce t.steps`. -/
theorem execTxL_own_nonce {t : Tx} {w w' : World} (h : execTxL E C fix t w = .ok w')
    {a : Bytes} {v v' : VectorAcct} (hv : w.st.acct a = .vector v)
    (hv' : w'.st.acct a = .vector v') : v'.nonce = ownNonceAfter C.hash a v.nonce t.steps := by
  unfold execTxL at h
  split at h
  · rename_i wEnd hEnd
    simp only [Except.ok.injEq] at h
    subst h
    obtain ⟨u, hu, hun⟩ := execFromL_own_nonce hEnd hv
    rw [sweep_acct] at hv'
    split at hv'
    · cases hv'
    · rw [hu] at hv'
      cases hv'
      exact hun
  · cases h

/-- The signer steps of transaction `k` of the run if it commits, none if it fails (a failed
    transaction changes nothing). -/
def committedSteps (E : Env) (C : Crypto) (fix : Bool) (w₀ : World) (txs : Nat → Tx) (k : Nat) :
    List SignerStep :=
  match execTxL E C fix (txs k) (stateAt E C fix w₀ txs k) with
  | .ok _ => (txs k).steps
  | .error _ => []

/-- The signer steps of the committed transactions among `i`, …, `i + d - 1`, in order: the
    steps of a life from the state after transaction `i - 1`. -/
def lifeSteps (E : Env) (C : Crypto) (fix : Bool) (w₀ : World) (txs : Nat → Tx) (i : Nat) :
    Nat → List SignerStep
  | 0 => []
  | d + 1 => lifeSteps E C fix w₀ txs i d ++ committedSteps E C fix w₀ txs (i + d)

variable {w₀ : World} {txs : Nat → Tx}

/-- **Along a life, a vector's own nonce is `ownNonceAfter` of the life's steps.** If `a` holds a
    vector account `v₀` after transaction `i - 1` (in `stateAt … i`) and a vector account in every
    state up to `stateAt … (i + d)`, then in that last state its nonce is
    `ownNonceAfter C.hash a v₀.nonce (lifeSteps … i d)`. -/
theorem stateAt_own_nonce {a : Bytes} {i : Nat} {v₀ : VectorAcct}
    (h0 : (stateAt E C fix w₀ txs i).st.acct a = .vector v₀) :
    ∀ d, (∀ j, i ≤ j → j ≤ i + d → ∃ v, (stateAt E C fix w₀ txs j).st.acct a = .vector v) →
      ∃ v, (stateAt E C fix w₀ txs (i + d)).st.acct a = .vector v ∧
        v.nonce = ownNonceAfter C.hash a v₀.nonce (lifeSteps E C fix w₀ txs i d)
  | 0, _ => ⟨v₀, h0, rfl⟩
  | d + 1, hpres => by
    obtain ⟨v, hv, hvn⟩ := stateAt_own_nonce h0 d (fun j h1 h2 => hpres j h1 (by omega))
    obtain ⟨v', hv'⟩ := hpres (i + d + 1) (by omega) (by omega)
    rw [show i + (d + 1) = i + d + 1 by omega]
    refine ⟨v', hv', ?_⟩
    simp only [lifeSteps]
    rw [ownNonceAfter_append, ← hvn]
    unfold committedSteps
    split
    · rename_i w' hok
      rw [stateAt_succ_of_ok hok] at hv'
      exact execTxL_own_nonce hok hv hv'
    · rename_i e herr
      have hsame : stateAt E C fix w₀ txs (i + d + 1) = stateAt E C fix w₀ txs (i + d) := by
        show stepTx E C fix _ _ = _
        simp [stepTx, herr]
      rw [hsame, hv] at hv'
      cases hv'
      rfl

/-- Every step of a life carries the message of one of the run's transactions. -/
theorem message_mem_lifeSteps {i : Nat} {s : SignerStep} :
    ∀ {d : Nat}, s ∈ lifeSteps E C fix w₀ txs i d → ∃ k, s.message = (txs k).message
  | 0, h => absurd h List.not_mem_nil
  | d + 1, h => by
    simp only [lifeSteps] at h
    rcases List.mem_append.mp h with h | h
    · exact message_mem_lifeSteps h
    · unfold committedSteps at h
      split at h
      · obtain ⟨ix, -, hix⟩ := List.mem_flatMap.mp h
        cases ix with
        | advance vu es =>
          obtain ⟨e, -, rfl⟩ := List.mem_map.mp hix
          exact ⟨i + d, rfl⟩
        | passthrough _ _ => exact absurd hix List.not_mem_nil
        | op _ => exact absurd hix List.not_mem_nil
      · exact absurd h List.not_mem_nil

/-- **With the fix, two lives of a vector address never hold the same own nonce** (state.rs:36-38,
    error.rs:34-37, Readme.md:333), for lives created by `Initialize` alone. Take the hypotheses of
    `fixed_first_nonces_differ` (the fix, slots that never decrease, a swept start, different
    newest SlotHashes entries for the two creation slots if they differ; transactions `p < q` each
    leaving at `a`, free before them, exactly the account `Initialize` writes), SHA-256's 32-byte
    outputs, a 32-byte address and 32-byte messages. Follow the first life for `d₁` transactions and the second for
    `d₂`, `a` holding a vector in every state along each. With `NoCollisionOn` over the inputs of
    the two lives' own-nonce chains so far (`ownInputs` of each life's signer steps, `lifeSteps`:
    the creation input `SHA256(key) ‖ entry(slot)`, then for each own-nonce entry for `a` in the
    life's committed transactions, `message ‖ link ‖ a ‖ next key` with `link` the chain's value
    before it), `a`'s nonce at the end of the one differs from its nonce at the end of the other.
    As `d₁` and `d₂` are any lengths, no nonce `a` holds at the end of a transaction of the first
    life is one it holds at the end of a transaction of the second.

    `execTxL_own_nonce` shows that `a`'s nonce at every transaction boundary of a life is the
    chain's link there; that it is also the link before each entry inside a transaction, so that
    the `NoCollisionOn` set holds exactly the bytes those entries hashed, follows the same way
    (`Bridge.own_input_at` within one `Advance`) but is not proven here as a lemma. -/
theorem fixed_lives_never_share_a_nonce (hw : Swept w₀)
    (hmono : ∀ i j, i ≤ j → (txs i).slot ≤ (txs j).slot) (hH : ∀ x, (C.hash x).length = 32)
    {a key key' : Bytes} {sch sch' : Scheme} (ha : a.length = 32)
    (hmsg : ∀ k, (txs k).message.length = 32) {p q : Nat} (hpq : p < q)
    (hentry : E.entry (txs p).slot = E.entry (txs q).slot → (txs p).slot = (txs q).slot)
    (hp : ∀ v, (stateAt E C true w₀ txs p).st.acct a ≠ .vector v)
    (hp' : (stateAt E C true w₀ txs (p + 1)).st.acct a =
      .vector (newVector E C (txs p).slot sch key))
    (hq : ∀ v, (stateAt E C true w₀ txs q).st.acct a ≠ .vector v)
    (hq' : (stateAt E C true w₀ txs (q + 1)).st.acct a =
      .vector (newVector E C (txs q).slot sch' key'))
    {d₁ d₂ : Nat}
    (hl₁ : ∀ j, p + 1 ≤ j → j ≤ p + 1 + d₁ →
      ∃ v, (stateAt E C true w₀ txs j).st.acct a = .vector v)
    (hl₂ : ∀ j, q + 1 ≤ j → j ≤ q + 1 + d₂ →
      ∃ v, (stateAt E C true w₀ txs j).st.acct a = .vector v)
    (hnc : NoCollisionOn C.hash
      (ownInputs C.hash (C.hash key ++ E.entry (txs p).slot) a
          (lifeSteps E C true w₀ txs (p + 1) d₁) ++
        ownInputs C.hash (C.hash key' ++ E.entry (txs q).slot) a
          (lifeSteps E C true w₀ txs (q + 1) d₂)))
    {v₁ v₂ : VectorAcct}
    (hv₁ : (stateAt E C true w₀ txs (p + 1 + d₁)).st.acct a = .vector v₁)
    (hv₂ : (stateAt E C true w₀ txs (q + 1 + d₂)).st.acct a = .vector v₂) :
    v₁.nonce ≠ v₂.nonce := by
  have hne := (fixed_first_nonces_differ hw hmono hpq hentry hp hp' hq hq').1
  obtain ⟨u₁, hu₁, hun₁⟩ := stateAt_own_nonce hp' d₁ hl₁
  obtain ⟨u₂, hu₂, hun₂⟩ := stateAt_own_nonce hq' d₂ hl₂
  rw [hv₁] at hu₁
  cases hu₁
  rw [hv₂] at hu₂
  cases hu₂
  have hm₁ : ∀ s ∈ lifeSteps E C true w₀ txs (p + 1) d₁, s.message.length = 32 := fun s hs => by
    obtain ⟨k, hk⟩ := message_mem_lifeSteps hs
    rw [hk]
    exact hmsg k
  have hm₂ : ∀ s ∈ lifeSteps E C true w₀ txs (q + 1) d₂, s.message.length = 32 := fun s hs => by
    obtain ⟨k, hk⟩ := message_mem_lifeSteps hs
    rw [hk]
    exact hmsg k
  rw [hun₁, hun₂]
  simp only [newVector, firstNonce]
  rw [← List.take_length (l := lifeSteps E C true w₀ txs (p + 1) d₁), ownNonceAfter_take,
    ← List.take_length (l := lifeSteps E C true w₀ txs (q + 1) d₂), ownNonceAfter_take]
  exact chains_disjoint (ownShape hH (length_creation_input hH _ _) ha hm₁)
    (ownShape hH (length_creation_input hH _ _) ha hm₂) hne hnc _ _
    (ownCount_le _ _ _) (ownCount_le _ _ _)

end Life


/-! ## The attack, run end to end -/

namespace Example

/-- A stand-in for SHA-256 (two bytes: length and sum), small enough for `decide`. -/
def toyHash (x : Bytes) : Bytes := [x.length.toUInt8, x.foldl (· + ·) 0]

/-- A stand-in signature scheme: `sig` is valid for `key` over `msg` exactly when it is
    `toyHash (key ‖ msg)`. -/
def toyC : Crypto := ⟨toyHash, fun _ k msg sig => decide (sig = toyHash (k ++ msg)), fun _ => 0⟩

/-- Slot `s`'s entry is 40 copies of `s`; every derivation lands on `[1]`; rent is 1 lamport. -/
def toyE : Env where
  entry s := List.replicate 40 s.toUInt8
  entry40 _ := by simp
  vaddr _ _ := [1]
  rent _ := 1
  rent_pos _ := Nat.one_pos
  nonceRent := 1
  nonceRent_pos := Nat.one_pos

def a : Bytes := [1]
def r : Bytes := [2]
def key : Bytes := [7]
def m : Bytes := [9]

/-- The owner's signature for their `Advance` at slot 5, over the vector's first nonce. -/
def sig : Bytes := toyHash (key ++ signed (digestOf toyC m (firstNonce toyE toyC 5 key) a []))

def e : Entry := ⟨a, none, [], sig⟩

/-- Anyone's `Initialize` of the Ed25519 vector `a`, at slot 5. -/
def init : Tx := ⟨5, [], [.op (.initialize a .ed25519 key)]⟩

/-- The owner's transaction at slot 5: advance `a`, then withdraw every lamport to `r`. -/
def T : Tx := ⟨5, m, [.advance 10 [e], .passthrough [a] [.withdraw a r 1]]⟩

/-- `Initialize`; the owner's `T`; anyone's `Initialize` again; `T` again, unchanged. -/
def run : Nat → Tx
  | 0 => init
  | 1 => T
  | 2 => init
  | 3 => T
  | _ => ⟨5, [], []⟩

def genesis : World := ⟨⟨fun _ => .other⟩, fun _ => 0⟩

def isOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

theorem isOk_ok {ε α : Type} {x : Except ε α} (h : isOk x = true) : ∃ y, x = .ok y := by
  cases x with
  | ok y => exact ⟨y, rfl⟩
  | error _ => simp [isOk] at h

def errOf {ε α : Type} : Except ε α → Option ε
  | .ok _ => none
  | .error e => some e

def isOther : Acct → Bool
  | .other => true
  | _ => false

theorem isOther_eq {x : Acct} (h : isOther x = true) : x = .other := by
  cases x <;> simp_all [isOther]

/-- The creation slot of the vector at `a`, if there is one. -/
def createdAt (w : World) : Option Nat :=
  match w.st.acct a with
  | .vector v => some v.created
  | _ => none

/-- **The receiver is paid twice.** In the program as it is, the owner's one transaction `T`
    lands twice in this run: `r`, which starts with nothing, ends with the withdrawn lamport
    twice. -/
theorem replay_pays_twice : (stateAt toyE toyC false genesis run 4).lamports r = 2 := by decide +kernel

/-- …and the vector was created twice in slot 5, which the fix rules out
    (`fixed_recreation_later_slot`): free before transaction 0, created in slot 5 by it, gone
    after `T`, created in slot 5 again by transaction 2. -/
theorem created_twice_in_one_slot :
    createdAt (stateAt toyE toyC false genesis run 0) = none ∧
    createdAt (stateAt toyE toyC false genesis run 1) = some 5 ∧
    createdAt (stateAt toyE toyC false genesis run 2) = none ∧
    createdAt (stateAt toyE toyC false genesis run 3) = some 5 := by decide +kernel

/-- **With the fix, `r` receives nothing in this run.** -/
theorem fixed_pays_nothing : (stateAt toyE toyC true genesis run 4).lamports r = 0 := by decide +kernel

/-- With the fix, `T` fails with `FreshVector` (its `Withdraw` would empty the vector in its
    creation slot), and the second `Initialize` fails as the vector is still there. -/
theorem fixed_refuses :
    errOf (execTxL toyE toyC true T (stateAt toyE toyC true genesis run 1)) = some .freshVector ∧
    errOf (execTxL toyE toyC true init (stateAt toyE toyC true genesis run 2)) =
      some .alreadyInitialized := by
  decide +kernel

/-- `withdraw_replay` applies to this run (all its hypotheses hold here, so it is not vacuous):
    the owner's entry `e` is accepted again on the re-created vector. -/
theorem withdraw_replay_applies :
    advanceEntry toyC m 5 (stateAt toyE toyC false genesis run 3).st e =
      .ok ((stateAt toyE toyC false genesis run 3).st.set a
        (.vector { newVector toyE toyC 5 .ed25519 key with
          nonce := digestOf toyC m (firstNonce toyE toyC 5 key) a e.nextKey })) :=
  (withdraw_replay (txs := run) (p := 0) (q := 2) (pre := []) (rest := _) (esPre := [])
    (esPost := []) (by decide) rfl (isOk_ok (by decide +kernel)) rfl (isOk_ok (by decide +kernel))
    (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil) rfl rfl
    (isOther_eq (by decide +kernel)) rfl (isOk_ok (by decide +kernel))).2.2.2.2.2.2

/-- `withdraw_replay_tx` applies to this run too: from the re-created vector, the very same `T`
    commits again, leaves `a` gone, and pays `r` the lamport again. -/
theorem withdraw_replay_tx_applies :
    ∃ w', execTxL toyE toyC false T (stateAt toyE toyC false genesis run 3) = .ok w' ∧
      w'.st.acct a = .other ∧ w'.lamports r = (stateAt toyE toyC false genesis run 3).lamports r + 1 :=
  withdraw_replay_tx (txs := run) (p := 0) (q := 2) (by decide) rfl (isOk_ok (by decide +kernel)) rfl
    (isOk_ok (by decide +kernel)) rfl rfl (isOther_eq (by decide +kernel)) rfl
    (isOk_ok (by decide +kernel)) (by decide +kernel)

/-- The one-transaction variant: the owner's transaction itself creates the vector, acts with it
    and empties it, `[Initialize, Advance, Passthrough [Withdraw everything]]`. -/
def T1 : Tx := ⟨5, m, [.op (.initialize a .ed25519 key), .advance 10 [e],
  .passthrough [a] [.withdraw a r 1]]⟩

/-- `T1`, then `T1` again, unchanged, in the same slot. -/
def run1 : Nat → Tx
  | 0 => T1
  | 1 => T1
  | _ => ⟨5, [], []⟩

/-- **The one-transaction variant pays twice.** In the program as it is, the very same `T1`
    lands twice in slot 5: it re-creates the vector itself, at the same first nonce, and `r` is
    paid twice. No separate re-`Initialize` is needed. (On chain the `Initialize` payer signs
    inside the instruction, so its signer flag is in the signed bytes and only a holder of the
    payer's key can replay.) -/
theorem oneTx_replay_pays_twice : (stateAt toyE toyC false genesis run1 2).lamports r = 2 := by
  decide +kernel

/-- …and with the fix, `T1` fails the first time (its `Withdraw` would empty the vector in its
    creation slot), so `r` receives nothing. -/
theorem oneTx_fixed_pays_nothing : (stateAt toyE toyC true genesis run1 2).lamports r = 0 := by
  decide +kernel

/-- `fixed_no_withdraw_replay` applies to `run` with the fix: after the first `Initialize`, the
    owner's `T` in the same slot does not leave `a` gone. -/
theorem fixed_no_withdraw_replay_applies :
    (stateAt toyE toyC true genesis run 2).st.acct a ≠ .other :=
  fixed_no_withdraw_replay (txs := run) (p := 0) (fun _ _ => rfl) rfl (isOk_ok (by decide +kernel))
    rfl

/-- `withdraw_requires_signature` applies to the owner's `T`, committed in `run` without the fix:
    its `Withdraw` ran after its first `Advance`, at index 0, which ran from the world `T` started
    in. -/
theorem withdraw_requires_signature_applies :
    ∃ q < 1, ∃ vu es wq, T.ixs[q]? = some (.advance vu es) ∧
      execFromL toyE toyC false T.slot T.message T.ixs 0 (T.ixs.take q)
        (stateAt toyE toyC false genesis run 1) = .ok wq := by
  obtain ⟨w, h⟩ := isOk_ok (show isOk (execTxL toyE toyC false T
    (stateAt toyE toyC false genesis run 1)) = true by decide +kernel)
  obtain ⟨q, hq, vu, es, wq, h₁, -, h₂, -⟩ :=
    withdraw_requires_signature h (p := 1) rfl (List.mem_singleton_self _)
  exact ⟨q, hq, vu, es, wq, h₁, h₂⟩

/-- The owner's signature at slot 6, over the vector's first nonce of slot 5. -/
def sigClose : Bytes :=
  toyHash (key ++ signed (digestOf toyC m (firstNonce toyE toyC 5 key) a []))

/-- The owner's transaction at slot 6: advance `a`, then close it to `r`. -/
def TClose : Tx := ⟨6, m, [.advance 10 [⟨a, none, [], sigClose⟩], .passthrough [a] [.close a r none]]⟩

/-- `Initialize` in slot 5; the owner closes the vector in slot 6, past its creation slot;
    `Initialize` again in slot 6. -/
def run2 : Nat → Tx
  | 0 => init
  | 1 => TClose
  | 2 => ⟨6, [], [.op (.initialize a .ed25519 key)]⟩
  | _ => ⟨6, [], []⟩

/-- `fixed_first_nonces_differ` applies to `run2` with the fix: all its hypotheses hold, the
    two-slot `hentry` included, and the two lives of `a` start from different creation inputs. -/
theorem fixed_first_nonces_differ_applies :
    toyC.hash key ++ toyE.entry (run2 0).slot ≠ toyC.hash key ++ toyE.entry (run2 2).slot := by
  have hs : ∀ i, (run2 i).slot = if i = 0 then 5 else 6 := by
    intro i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => rfl
  obtain ⟨w₁, h₁⟩ := isOk_ok (show isOk (execTxL toyE toyC true (run2 0)
    (stateAt toyE toyC true genesis run2 0)) = true by decide +kernel)
  obtain ⟨w₃, h₃⟩ := isOk_ok (show isOk (execTxL toyE toyC true (run2 2)
    (stateAt toyE toyC true genesis run2 2)) = true by decide +kernel)
  have hgone := isOther_eq (show isOther ((stateAt toyE toyC true genesis run2 2).st.acct a) = true
    by decide +kernel)
  exact (fixed_first_nonces_differ (E := toyE) (C := toyC) (w₀ := genesis) (txs := run2) (p := 0)
    (q := 2) (fun _ _ => rfl)
    (fun i j hij => by rw [hs, hs]; split <;> split <;> omega) (by decide) (by decide)
    (fun v h => by cases h)
    (by rw [stateAt_succ_of_ok h₁]; exact (execTxL_initialize rfl h₁).2)
    (fun v h => by rw [hgone] at h; cases h)
    (by rw [stateAt_succ_of_ok h₃]; exact (execTxL_initialize rfl h₃).2)).1

/-! ### Two lives, with 32-byte stand-ins -/

/-- A 32-byte stand-in for SHA-256: the input's length, then its last 31 bytes (zero-padded). -/
def hash32 (x : Bytes) : Bytes :=
  x.length.toUInt8 :: ((List.replicate 31 0 ++ x).drop x.length).take 31

theorem hash32_length (x : Bytes) : (hash32 x).length = 32 := by
  simp only [hash32, List.length_cons, List.length_take, List.length_drop, List.length_append,
    List.length_replicate]
  omega

/-- `hash32`, and a stand-in scheme: `sig` is valid for `key` over `msg` exactly when it is
    `hash32 (key ‖ msg)`. -/
def C32 : Crypto := ⟨hash32, fun _ k msg sig => decide (sig = hash32 (k ++ msg)), fun _ => 0⟩

def a32 : Bytes := List.replicate 32 1
def r32 : Bytes := List.replicate 32 2
def m32 : Bytes := List.replicate 32 9

/-- Slot `s`'s entry is 40 copies of `s`; every derivation lands on `a32`; rent is 1 lamport. -/
def E32 : Env where
  entry s := List.replicate 40 s.toUInt8
  entry40 _ := by simp
  vaddr _ _ := a32
  rent _ := 1
  rent_pos _ := Nat.one_pos
  nonceRent := 1
  nonceRent_pos := Nat.one_pos

/-- The nonce after the owner's first `Advance` of the first life. -/
def n32 : Bytes := digestOf C32 m32 (firstNonce E32 C32 5 key) a32 []

/-- First life: `Initialize` in slot 5, an `Advance` in slot 5, then in slot 6 an `Advance` and a
    `Close`; second life: `Initialize` again in slot 6. Every message is `m32`. -/
def lives : Nat → Tx
  | 0 => ⟨5, m32, [.op (.initialize a32 .ed25519 key)]⟩
  | 1 => ⟨5, m32, [.advance 10 [⟨a32, none, [],
      hash32 (key ++ signed (digestOf C32 m32 (firstNonce E32 C32 5 key) a32 []))⟩]]⟩
  | 2 => ⟨6, m32, [.advance 10 [⟨a32, none, [], hash32 (key ++ signed (digestOf C32 m32 n32 a32 []))⟩],
      .passthrough [a32] [.close a32 r32 none]]⟩
  | 3 => ⟨6, m32, [.op (.initialize a32 .ed25519 key)]⟩
  | _ => ⟨6, m32, []⟩

/-- `fixed_lives_never_share_a_nonce` applies to `lives` with the fix: all its hypotheses hold
    together, `NoCollisionOn` over both lives' chain inputs included, and the vector's nonce late in
    its first life differs from its nonce in its second. -/
theorem fixed_lives_never_share_a_nonce_applies :
    ∃ v₁ v₂, (stateAt E32 C32 true genesis lives 2).st.acct a32 = .vector v₁ ∧
      (stateAt E32 C32 true genesis lives 4).st.acct a32 = .vector v₂ ∧ v₁.nonce ≠ v₂.nonce := by
  have hs : ∀ i, (lives i).slot = if i ≤ 1 then 5 else 6 := by
    intro i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | _ + 4 => rfl
  have hm : ∀ k, (lives k).message.length = 32 := by
    intro k
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | _ + 4 => rfl
  have vec_of : ∀ x : Acct, isVec x = true → ∃ v, x = .vector v := by
    intro x hx
    cases x with
    | vector v => exact ⟨v, rfl⟩
    | _ => cases hx
  obtain ⟨w₁, h₁⟩ := isOk_ok (show isOk (execTxL E32 C32 true (lives 0)
    (stateAt E32 C32 true genesis lives 0)) = true by decide +kernel)
  obtain ⟨w₃, h₃⟩ := isOk_ok (show isOk (execTxL E32 C32 true (lives 3)
    (stateAt E32 C32 true genesis lives 3)) = true by decide +kernel)
  have hgone := isOther_eq (show isOther ((stateAt E32 C32 true genesis lives 3).st.acct a32) = true
    by decide +kernel)
  obtain ⟨v₁, hv₁⟩ := vec_of _ (show isVec ((stateAt E32 C32 true genesis lives 2).st.acct a32) = true
    by decide +kernel)
  obtain ⟨v₂, hv₂⟩ := vec_of _ (show isVec ((stateAt E32 C32 true genesis lives 4).st.acct a32) = true
    by decide +kernel)
  have hv₁' := vec_of _ (show isVec ((stateAt E32 C32 true genesis lives 1).st.acct a32) = true
    by decide +kernel)
  refine ⟨v₁, v₂, hv₁, hv₂, ?_⟩
  exact fixed_lives_never_share_a_nonce (E := E32) (C := C32) (w₀ := genesis) (txs := lives)
    (p := 0) (q := 3) (d₁ := 1) (d₂ := 0) (fun _ _ => rfl)
    (fun i j hij => by rw [hs, hs]; split <;> split <;> omega) hash32_length (by decide) hm
    (by decide) (by decide) (fun v h => by cases h)
    (by rw [stateAt_succ_of_ok h₁]; exact (execTxL_initialize rfl h₁).2)
    (fun v h => by rw [hgone] at h; cases h)
    (by rw [stateAt_succ_of_ok h₃]; exact (execTxL_initialize rfl h₃).2)
    (fun j h₁ h₂ => by
      obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
      · exact hv₁'
      · exact ⟨v₁, hv₁⟩)
    (fun j h₁ h₂ => by
      obtain rfl : j = 4 := by omega
      exact ⟨v₂, hv₂⟩)
    (by unfold NoCollisionOn; decide +kernel) hv₁ hv₂

end Example

end Lifecycle
end VectorModel

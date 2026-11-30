/-
  VectorModel.Chain: the hash chains behind Vector's replay protection.

  Every account of the program that holds a nonce holds the current link of a hash chain.
  A vector account's own nonce (initialize.rs:93,166; scheme.rs:155-161):

      n₀    = SHA256(seed ‖ slot-hash entry)                         72-byte input
      nᵢ₊₁  = SHA256(messageᵢ ‖ nᵢ ‖ address ‖ next_keyᵢ)            96 + |next_keyᵢ| bytes

  A nonce account of the vector at `vector address` (state.rs:178-185, 219-221;
  advance.rs:124-129):

      N₀    = SHA256("nonce" ‖ address ‖ slot-hash entry)            77-byte input
      Nᵢ₊₁  = SHA256(messageᵢ ‖ SHA256(Nᵢ ‖ vᵢ) ‖ vector address ‖ next_keyᵢ)

  where `vᵢ` is the vector's own nonce at that step and `Nᵢ ‖ vᵢ` is a 64-byte inner input.
  A step accepts only a signature over `signed` of the link it installs (scheme.rs:155-161).

  Scope of this file:
  * These are per-life, per-address facts. Each chain is one life of one account at one
    address: one creation input, then the steps that move that account's nonce, in order.
    `msg i`, `key i` (and `vn i`) are parameters standing for that life's history. A closed
    and re-created account is a second chain; `chains_disjoint` and `na_chains_disjoint`
    relate two lives with different creation inputs, and `no_cross_account_replay` and
    `na_no_cross_account_replay` relate two addresses.
  * They are facts about the recurrences alone. Nothing here mentions `State`, `advance` or
    `execTx`. Linking these chains to the model's runs is done elsewhere, in Bridge.lean.
  * Besides 32-byte outputs (`Shape.hash32`, `NaShape.hash32`), the one assumption about
    SHA-256 is `NoCollisionOn H S`: no two different inputs in the finite list `S` hash
    alike. The hash is never assumed injective everywhere. In the chain theorems, `S` is
    made of inputs the scenario hashes: the chains' own outer and inner inputs and, for a
    statement about an outstanding authorization, the inputs its signer hashed to make the
    digest. (The hash lemmas `signature_binds_step` and `signedNonce_*` take the caller's
    `S`.) If a theorem's other hypotheses hold and its conclusion fails, two different
    inputs of its `S` hash alike.
  * Nothing here is about signature schemes. These lemmas start from equal digests. The step
    from a signature the program accepted to a digest the key holder chose is in Bridge.lean:
    `signed_injective`, and a hypothesis that the run's verifications are no forgeries
    (`RunSignedOnly`, or per entry the message it verified being one the holder signed); the
    `"vector:"` prefix matters only for a key also used outside Vector
    (`signed_input_mem_multi`).
-/
import VectorModel.Model

namespace VectorModel

/-- No two different inputs in `S` hash alike: collision resistance for the finitely many
    inputs listed in `S`, and nothing more. -/
def NoCollisionOn (H : Bytes → Bytes) (S : List Bytes) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, H x = H y → x = y

/-- Collision freedom on `T` carries over to any `S` whose members are all in `T`. -/
theorem NoCollisionOn.mono {H : Bytes → Bytes} {S T : List Bytes} (h : NoCollisionOn H T)
    (hst : ∀ x ∈ S, x ∈ T) : NoCollisionOn H S :=
  fun x hx y hy hxy => h x (hst x hx) y (hst y hy) hxy

/-- Collision freedom on `S` gives it on `S ++ S`. -/
theorem NoCollisionOn.self_append {H : Bytes → Bytes} {S : List Bytes} (h : NoCollisionOn H S) :
    NoCollisionOn H (S ++ S) :=
  h.mono fun _ hx => (List.mem_append.mp hx).elim id id

/-! ## A vector account's own nonce -/

section Chain

variable (H : Bytes → Bytes) (init addr : Bytes) (msg key : Nat → Bytes)

/-- The input hashed to make nonce `i` in one life of the vector account at `addr`: the
    creation input `init` (`seed ‖ slot-hash entry`, initialize.rs:166), then one
    `message ‖ nonce ‖ address ‖ next_key` per step over the account's own nonce
    (scheme.rs:155). `msg i` and `key i` are the message and next key of that life's
    `i`-th such step. -/
def inputAt : Nat → Bytes
  | 0 => init
  | i + 1 => msg i ++ H (inputAt i) ++ addr ++ key i

/-- Nonce `i` of that life, `H (inputAt i)`. Step `i` moves the account from `nonceAt i` to
    `nonceAt (i + 1)` and accepts only a signature over `signed (nonceAt (i + 1))`
    (scheme.rs:155-161). -/
def nonceAt (i : Nat) : Bytes := H (inputAt H init addr msg key i)

/-- Every input the account's creation and its first `n` steps hash: `inputAt 0` to
    `inputAt n`. -/
def runInputs (n : Nat) : List Bytes := (List.range (n + 1)).map (inputAt H init addr msg key)

end Chain

/-- The byte lengths the program fixes for a vector account's chain: SHA-256 outputs 32
    bytes; the creation input is `seed[32] ‖ slot-hash entry[40]` (initialize.rs:93,166;
    state.rs:132); the address is 32 bytes; every message is 32 bytes (advance.rs:146).
    Next keys may have any length. -/
structure Shape (H : Bytes → Bytes) (init addr : Bytes) (msg : Nat → Bytes) : Prop where
  hash32 : ∀ x, (H x).length = 32
  init72 : init.length = 72
  addr32 : addr.length = 32
  msg32 : ∀ i, (msg i).length = 32

section Theorems

variable {H : Bytes → Bytes} {init addr : Bytes} {msg key : Nat → Bytes}

/-- The first nonce hashes the creation input. -/
theorem nonceAt_zero : nonceAt H init addr msg key 0 = H init := rfl

/-- Step `i` installs `SHA256(msg i ‖ nonceAt i ‖ addr ‖ key i)`, the program's digest over
    the account's own nonce (scheme.rs:155,161). -/
theorem nonceAt_succ (i : Nat) :
    nonceAt H init addr msg key (i + 1) =
      H (msg i ++ nonceAt H init addr msg key i ++ addr ++ key i) := rfl

/-- `inputAt i` is one of the inputs of the first `n` steps when `i ≤ n`. -/
theorem mem_runInputs {n i : Nat} (hi : i ≤ n) :
    inputAt H init addr msg key i ∈ runInputs H init addr msg key n :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩

/-- A step input is `96 + |next key|` bytes long, never as short as the 72-byte creation
    input. -/
theorem length_inputAt_succ (hs : Shape H init addr msg) (i : Nat) :
    (inputAt H init addr msg key (i + 1)).length = 96 + (key i).length := by
  simp only [inputAt, List.length_append, hs.msg32, hs.hash32, hs.addr32]

/-- Every input of the chain is 72 bytes long (the creation input) or at least 96 (a step
    input). -/
theorem length_inputAt (hs : Shape H init addr msg) :
    ∀ i, (inputAt H init addr msg key i).length = 72 ∨
      96 ≤ (inputAt H init addr msg key i).length
  | 0 => .inl hs.init72
  | i + 1 => .inr (by rw [length_inputAt_succ hs]; omega)

/-- Two step inputs that are equal were made over the same nonce. -/
theorem nonce_eq_of_input_eq (hs : Shape H init addr msg) {i j : Nat}
    (h : inputAt H init addr msg key (i + 1) = inputAt H init addr msg key (j + 1)) :
    nonceAt H init addr msg key i = nonceAt H init addr msg key j := by
  simp only [inputAt, List.append_assoc] at h
  have h₁ := (List.append_inj h (by rw [hs.msg32, hs.msg32])).2
  exact (List.append_inj h₁ (by rw [hs.hash32, hs.hash32])).1

/-- **Equal nonces mean the same index and the same creation input.** Take two
    vector-account chains (two lives of one address, or of two addresses), with
    `NoCollisionOn` over the inputs of the first `n₁` steps of one and the first `n₂` steps
    of the other. If nonce `i ≤ n₁` of the first equals nonce `j ≤ n₂` of the second, then
    `i = j` and the two chains have the same creation input. -/
theorem nonce_eq_chains {init₁ init₂ addr₁ addr₂ : Bytes} {msg₁ key₁ msg₂ key₂ : Nat → Bytes}
    (hs₁ : Shape H init₁ addr₁ msg₁) (hs₂ : Shape H init₂ addr₂ msg₂) {n₁ n₂ : Nat}
    (hnc : NoCollisionOn H (runInputs H init₁ addr₁ msg₁ key₁ n₁ ++
      runInputs H init₂ addr₂ msg₂ key₂ n₂)) :
    ∀ i j, i ≤ n₁ → j ≤ n₂ →
      nonceAt H init₁ addr₁ msg₁ key₁ i = nonceAt H init₂ addr₂ msg₂ key₂ j →
      i = j ∧ init₁ = init₂ := by
  intro i
  induction i with
  | zero =>
    intro j _ hj heq
    have hx := hnc _ (List.mem_append_left _ (mem_runInputs (Nat.zero_le n₁)))
      _ (List.mem_append_right _ (mem_runInputs hj)) heq
    cases j with
    | zero => exact ⟨rfl, hx⟩
    | succ j' =>
      have hl := congrArg List.length hx
      rw [length_inputAt_succ hs₂] at hl
      simp only [inputAt, hs₁.init72] at hl
      omega
  | succ i ih =>
    intro j hi hj heq
    have hx := hnc _ (List.mem_append_left _ (mem_runInputs hi))
      _ (List.mem_append_right _ (mem_runInputs hj)) heq
    cases j with
    | zero =>
      have hl := congrArg List.length hx
      rw [length_inputAt_succ hs₁] at hl
      simp only [inputAt, hs₂.init72] at hl
      omega
    | succ j' =>
      simp only [inputAt, List.append_assoc] at hx
      have h₁ := (List.append_inj hx (by rw [hs₁.msg32, hs₂.msg32])).2
      have h₂ := (List.append_inj h₁ (by rw [hs₁.hash32, hs₂.hash32])).1
      obtain ⟨hij, hinit⟩ := ih j' (by omega) (by omega) h₂
      exact ⟨by omega, hinit⟩

/-- **A nonce pins the whole history** (Readme.md:249, 435). Take two vector-account
    chains, for instance this life's run and a pre-signed plan that shares its first steps
    and then follows the transactions the signer pre-signed, with `NoCollisionOn` over the
    inputs of the first `n₁` steps of one and the first `n₂` steps of the other. If nonce
    `i ≤ n₁` of the first equals nonce `j ≤ n₂` of the second, then `i = j`, the creation
    inputs are equal, the addresses are equal when `i > 0`, and every step `t < i` had the
    same message and the same next key in both. So the account reaches the nonce that a
    plan predicts after `i` steps only by having run exactly the plan's first `i` steps, in
    order. -/
theorem nonce_pins_history {init₁ init₂ addr₁ addr₂ : Bytes} {msg₁ key₁ msg₂ key₂ : Nat → Bytes}
    (hs₁ : Shape H init₁ addr₁ msg₁) (hs₂ : Shape H init₂ addr₂ msg₂) {n₁ n₂ : Nat}
    (hnc : NoCollisionOn H (runInputs H init₁ addr₁ msg₁ key₁ n₁ ++
      runInputs H init₂ addr₂ msg₂ key₂ n₂)) :
    ∀ i j, i ≤ n₁ → j ≤ n₂ →
      nonceAt H init₁ addr₁ msg₁ key₁ i = nonceAt H init₂ addr₂ msg₂ key₂ j →
      i = j ∧ init₁ = init₂ ∧ (0 < i → addr₁ = addr₂) ∧
        ∀ t < i, msg₁ t = msg₂ t ∧ key₁ t = key₂ t := by
  intro i
  induction i with
  | zero =>
    intro j _ hj heq
    obtain ⟨hij, hinit⟩ := nonce_eq_chains hs₁ hs₂ hnc 0 j (Nat.zero_le _) hj heq
    exact ⟨hij, hinit, fun h => absurd h (Nat.lt_irrefl 0), fun t ht => absurd ht (by omega)⟩
  | succ i ih =>
    intro j hi hj heq
    have hx := hnc _ (List.mem_append_left _ (mem_runInputs hi))
      _ (List.mem_append_right _ (mem_runInputs hj)) heq
    cases j with
    | zero =>
      have hl := congrArg List.length hx
      rw [length_inputAt_succ hs₁] at hl
      simp only [inputAt, hs₂.init72] at hl
      omega
    | succ j' =>
      simp only [inputAt, List.append_assoc] at hx
      obtain ⟨hm, hx₁⟩ := List.append_inj hx (by rw [hs₁.msg32, hs₂.msg32])
      obtain ⟨hn, hx₂⟩ := List.append_inj hx₁ (by rw [hs₁.hash32, hs₂.hash32])
      obtain ⟨ha, hk⟩ := List.append_inj hx₂ (by rw [hs₁.addr32, hs₂.addr32])
      obtain ⟨hij, hinit, -, hhist⟩ := ih j' (by omega) (by omega) hn
      subst hij
      refine ⟨rfl, hinit, fun _ => ha, fun t ht => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · exact hhist t ht
      · exact ⟨hm, hk⟩

/-- **Within one life, a vector account's own nonce never repeats.** With `NoCollisionOn`
    over the inputs of the life's first `n` steps, the nonces `nonceAt 0`, ..., `nonceAt n`
    are pairwise different. A step over a nonce account does not move this nonce
    (advance.rs:124-129), so it is not a step of this chain; a re-created account is
    another chain (`chains_disjoint`). -/
theorem nonce_never_repeats (hs : Shape H init addr msg) {n : Nat}
    (hnc : NoCollisionOn H (runInputs H init addr msg key n)) :
    ∀ i j, i < j → j ≤ n → nonceAt H init addr msg key i ≠ nonceAt H init addr msg key j :=
  fun i j hij hjn heq => by
    have := (nonce_eq_chains hs hs hnc.self_append i j (by omega) hjn heq).1
    omega

/-- Within one life, a nonce has one index: `nonceAt i = nonceAt j` with `i, j ≤ n` gives
    `i = j`, given `NoCollisionOn` over the inputs of the first `n` steps. -/
theorem nonceAt_inj (hs : Shape H init addr msg) {n : Nat}
    (hnc : NoCollisionOn H (runInputs H init addr msg key n)) {i j : Nat}
    (hi : i ≤ n) (hj : j ≤ n)
    (h : nonceAt H init addr msg key i = nonceAt H init addr msg key j) : i = j :=
  (nonce_eq_chains hs hs hnc.self_append i j hi hj h).1

/-- **No replay** (digest level). Step `i` accepts only a signature over
    `signed (nonceAt (i + 1))` (scheme.rs:155-161). Within one life, with `NoCollisionOn` over the inputs of
    the first `n` steps, two steps `i, j < n` never accept the same digest:
    `nonceAt (i + 1) = nonceAt (j + 1)` gives `i = j`. -/
theorem no_replay (hs : Shape H init addr msg) {n : Nat}
    (hnc : NoCollisionOn H (runInputs H init addr msg key n)) {i j : Nat}
    (hi : i < n) (hj : j < n)
    (h : nonceAt H init addr msg key (i + 1) = nonceAt H init addr msg key (j + 1)) :
    i = j := by
  have := nonceAt_inj hs hnc (by omega : i + 1 ≤ n) (by omega : j + 1 ≤ n) h
  omega

/-- Hash-level lemma for binding a signature to a step. If `x ∈ S`, `NoCollisionOn` holds
    over `S` and the inputs of the first `n` steps, and `H x` is the digest
    `nonceAt (j + 1)` that step `j < n` accepts, then `x` is exactly step `j`'s input
    `msg j ‖ nonceAt j ‖ addr ‖ key j`. With `S` the inputs whose digests the key holder
    signed, step `j`'s input is one of them. This is only a hash-level lemma: it takes
    `x ∈ S` and `H x = nonceAt (j + 1)` as hypotheses, and nothing here derives them from a
    signature the program verified. Bridge.lean does, from `signed_injective` and its
    no-forgery hypothesis (`signed_input_mem`, `own_step_signed`). -/
theorem signature_binds_step {S : List Bytes} {n j : Nat} {x : Bytes}
    (hnc : NoCollisionOn H (S ++ runInputs H init addr msg key n)) (hj : j < n)
    (hx : x ∈ S) (hsig : H x = nonceAt H init addr msg key (j + 1)) :
    x = inputAt H init addr msg key (j + 1) :=
  hnc x (List.mem_append_left _ hx) _ (List.mem_append_right _ (mem_runInputs (by omega))) hsig

/-- **Revocation** (digest level; Readme.md:251, 429). An authorization made over nonce
    `i ≤ n` of this life, with any 32-byte message `m` and any next key `k`, has digest
    `H (m ‖ nonceAt i ‖ addr ‖ k)`. With `NoCollisionOn` over its input and the inputs of
    the life's first `n` steps: if that digest is the one step `j < n` accepts
    (`nonceAt (j + 1)`, scheme.rs:155-161), then `j = i`, `m = msg i` and `k = key i`. So it lands at step `i`
    or not at all, and at step `i` only if that step ran exactly its message and next key.
    Once step `i` has run with another message or next key (say, an inert `Advance`), no
    step `j < n` of this life accepts it. -/
theorem signed_over_nonce_lands_only_there (hs : Shape H init addr msg) {n i j : Nat}
    (hi : i ≤ n) (hj : j < n) {m k : Bytes} (hm : m.length = 32)
    (hnc : NoCollisionOn H ((m ++ nonceAt H init addr msg key i ++ addr ++ k) ::
      runInputs H init addr msg key n))
    (h : H (m ++ nonceAt H init addr msg key i ++ addr ++ k) =
      nonceAt H init addr msg key (j + 1)) :
    j = i ∧ m = msg i ∧ k = key i := by
  have hrun : NoCollisionOn H (runInputs H init addr msg key n) :=
    hnc.mono fun _ hx => List.mem_cons_of_mem _ hx
  have hx := hnc _ List.mem_cons_self _
    (List.mem_cons_of_mem _ (mem_runInputs (by omega : j + 1 ≤ n))) h
  simp only [inputAt, List.append_assoc] at hx
  obtain ⟨hmm, hx₁⟩ := List.append_inj hx (by rw [hm, hs.msg32])
  obtain ⟨hnn, hx₂⟩ := List.append_inj hx₁ (by simp only [nonceAt, hs.hash32])
  have hkk := List.append_cancel_left hx₂
  have hij : i = j := nonceAt_inj hs hrun hi (by omega) hnn
  subst hij
  exact ⟨rfl, hmm, hkk⟩

/-- **Ordered pre-signing** (Readme.md:433-435), hash level. A signer pre-signs transaction 2
    over the nonce `H y` that transaction 1, with step input `y` (at least 96 bytes, as
    every step input is), would install. With `NoCollisionOn` over `y` and the inputs of
    the life's first `n` steps: if the life's nonce `j ≤ n` is `H y`, then `j = j' + 1` and
    step `j'` ran exactly `y`. `presigned_lands_after_first` applies this to the digest
    transaction 2 is accepted on. -/
theorem presigned_chain_runs_in_order (hs : Shape H init addr msg) {n j : Nat} {y : Bytes}
    (hnc : NoCollisionOn H (y :: runInputs H init addr msg key n)) (hj : j ≤ n)
    (hy : 96 ≤ y.length) (h : nonceAt H init addr msg key j = H y) :
    ∃ j', j = j' + 1 ∧ inputAt H init addr msg key (j' + 1) = y := by
  cases j with
  | zero =>
    have hx := hnc _ (List.mem_cons_of_mem _ (mem_runInputs (Nat.zero_le n))) y
      List.mem_cons_self h
    have hl := congrArg List.length hx
    simp only [inputAt, hs.init72] at hl
    omega
  | succ j' =>
    exact ⟨j', rfl, hnc _ (List.mem_cons_of_mem _ (mem_runInputs hj)) y List.mem_cons_self h⟩

/-- **Transaction 2 lands only right after transaction 1** (Readme.md:435), digest level.
    Transaction 1 has step input `y` (at least 96 bytes, as every step input is), and
    transaction 2 is an authorization over the nonce `H y` it installs, with a 32-byte
    message `m₂` and next key `k₂`. With `NoCollisionOn` over both of their inputs and the
    inputs of the life's first `n` steps: if transaction 2's digest is the one step `j < n`
    accepts, then `j = j' + 1`, step `j'` ran exactly `y`, and step `j` ran `m₂` and
    `k₂`. -/
theorem presigned_lands_after_first (hs : Shape H init addr msg) {n j : Nat}
    {y m₂ k₂ : Bytes}
    (hnc : NoCollisionOn H ((m₂ ++ H y ++ addr ++ k₂) :: y :: runInputs H init addr msg key n))
    (hj : j < n) (hm₂ : m₂.length = 32) (hy : 96 ≤ y.length)
    (h : H (m₂ ++ H y ++ addr ++ k₂) = nonceAt H init addr msg key (j + 1)) :
    ∃ j', j = j' + 1 ∧ inputAt H init addr msg key (j' + 1) = y ∧ m₂ = msg j ∧
      k₂ = key j := by
  have hx := hnc _ List.mem_cons_self _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_runInputs (by omega : j + 1 ≤ n)))) h
  simp only [inputAt, List.append_assoc] at hx
  obtain ⟨hmm, hx₁⟩ := List.append_inj hx (by rw [hm₂, hs.msg32])
  obtain ⟨hyy, hx₂⟩ := List.append_inj hx₁ (by simp only [hs.hash32])
  have hkk := List.append_cancel_left hx₂
  obtain ⟨j', hj', hy'⟩ := presigned_chain_runs_in_order hs
    (hnc.mono fun _ hz => List.mem_cons_of_mem _ hz) (by omega : j ≤ n) hy hyy.symm
  exact ⟨j', hj', hy', hmm, hkk⟩

/-- **Lives with different creation inputs never share a nonce**, the chain-level half of
    "a re-created account never holds a nonce it held before" (state.rs:36-38;
    Readme.md:333). Two vector-account chains with different creation inputs never share a
    nonce, with `NoCollisionOn` over the inputs of the first `n₁` steps of one and the first
    `n₂` steps of the other. This holds whatever their addresses; two lives of one address
    are the case re-creation needs. Their creation inputs `seed ‖ slot-hash entry` differ
    when the slot-hash entries do (initialize.rs:166; state.rs:130-131). Not here, but in
    Lifecycle.lean: with the proposed `Withdraw` fix, and different newest entries for different
    slots, two creations of one address do get different entries
    (`Lifecycle.fixed_creation_inputs_differ`); in the program as it is they need not
    (`Lifecycle.withdraw_replay`). Bridge.lean applies this theorem to runs
    (`runSteps_lives_disjoint`), and Lifecycle.lean to two lives of an address
    (`Lifecycle.fixed_lives_never_share_a_nonce`). -/
theorem chains_disjoint {init₁ init₂ addr₁ addr₂ : Bytes} {msg₁ key₁ msg₂ key₂ : Nat → Bytes}
    (hs₁ : Shape H init₁ addr₁ msg₁) (hs₂ : Shape H init₂ addr₂ msg₂) (hinit : init₁ ≠ init₂)
    {n₁ n₂ : Nat}
    (hnc : NoCollisionOn H (runInputs H init₁ addr₁ msg₁ key₁ n₁ ++
      runInputs H init₂ addr₂ msg₂ key₂ n₂)) :
    ∀ i j, i ≤ n₁ → j ≤ n₂ →
      nonceAt H init₁ addr₁ msg₁ key₁ i ≠ nonceAt H init₂ addr₂ msg₂ key₂ j :=
  fun i j hi hj heq => hinit (nonce_eq_chains hs₁ hs₂ hnc i j hi hj heq).2

/-- **No replay across accounts.** Two vector accounts at different addresses `a ≠ b` never
    accept the same digest: with `NoCollisionOn` over the inputs of both chains, step
    `i < nA` of one and step `j < nB` of the other install different nonces. The creation
    inputs may be equal. The first nonce is `SHA256(seed ‖ slot-hash entry)`, with
    `seed = SHA256(key bytes)` and neither scheme nor address (initialize.rs:87-95,166), so
    two accounts of different schemes created from the same key bytes in one slot start at
    the same nonce. The address in every digest (scheme.rs:155) keeps them apart. -/
theorem no_cross_account_replay {initA initB a b : Bytes} {msgA keyA msgB keyB : Nat → Bytes}
    (hsA : Shape H initA a msgA) (hsB : Shape H initB b msgB) (hab : a ≠ b) {nA nB : Nat}
    (hnc : NoCollisionOn H (runInputs H initA a msgA keyA nA ++
      runInputs H initB b msgB keyB nB)) :
    ∀ i < nA, ∀ j < nB,
      nonceAt H initA a msgA keyA (i + 1) ≠ nonceAt H initB b msgB keyB (j + 1) := by
  intro i hi j hj heq
  have hx := hnc _ (List.mem_append_left _ (mem_runInputs (by omega : i + 1 ≤ nA)))
    _ (List.mem_append_right _ (mem_runInputs (by omega : j + 1 ≤ nB))) heq
  simp only [inputAt, List.append_assoc] at hx
  have h₁ := (List.append_inj hx (by rw [hsA.msg32, hsB.msg32])).2
  have h₂ := (List.append_inj h₁ (by rw [hsA.hash32, hsB.hash32])).2
  exact hab (List.append_inj h₂ (by rw [hsA.addr32, hsB.addr32])).1

end Theorems

/-! ## A nonce account's nonce -/

/-- `NONCE_TAG` (state.rs:144): the five bytes `"nonce"`. -/
def nonceTag : Bytes := "nonce".toUTF8.toList

/-- `"nonce"` is five bytes. -/
theorem length_nonceTag : nonceTag.length = 5 := by decide +kernel

/-- What `NonceAccount::new` hashes into a nonce account's first nonce (state.rs:178-185):
    `"nonce" ‖ the nonce account's address ‖ the latest slot-hash entry`. -/
def naGenesis (naddr entry : Bytes) : Bytes := nonceTag ++ naddr ++ entry

/-- A creation input from a 32-byte address and a 40-byte slot-hash entry (state.rs:132) is
    77 bytes long. -/
theorem length_naGenesis {naddr entry : Bytes} (ha : naddr.length = 32)
    (he : entry.length = 40) : (naGenesis naddr entry).length = 77 := by
  simp only [naGenesis, List.length_append, length_nonceTag, ha, he]

/-- Equal creation inputs of nonce accounts with addresses of one length have the same
    address and the same slot-hash entry. -/
theorem naGenesis_inj {naddr naddr' entry entry' : Bytes}
    (ha : naddr.length = naddr'.length) (h : naGenesis naddr entry = naGenesis naddr' entry') :
    naddr = naddr' ∧ entry = entry' := by
  simp only [naGenesis, List.append_assoc] at h
  exact List.append_inj (List.append_cancel_left h) ha

section NonceChain

variable (H : Bytes → Bytes) (init vaddr : Bytes) (msg key vn : Nat → Bytes)

/-- The input hashed to make nonce `i` in one life of a nonce account of the vector at
    `vaddr`: the creation input `init` (`naGenesis`, state.rs:181), then per step over this
    nonce account `message ‖ SHA256(nonce ‖ vector nonce) ‖ vector address ‖ next_key`
    (advance.rs:124-129; state.rs:219-221; scheme.rs:155). `vn i` is the vector's own nonce
    at the nonce account's `i`-th step; `msg i` and `key i` are that step's message and
    next key. -/
def naInputAt : Nat → Bytes
  | 0 => init
  | i + 1 => msg i ++ H (H (naInputAt i) ++ vn i) ++ vaddr ++ key i

/-- Nonce `i` of that life, `H (naInputAt i)`. The nonce account's step `i` moves it from
    `naNonceAt i` to `naNonceAt (i + 1)` and accepts only a signature over
    `signed (naNonceAt (i + 1))` (advance.rs:126-128). -/
def naNonceAt (i : Nat) : Bytes := H (naInputAt H init vaddr msg key vn i)

/-- The inner input of the nonce account's step `i`, `naNonceAt i ‖ vn i`: 64 bytes in the
    program, two 32-byte nonces (state.rs:49,170). Its hash, `NonceAccount::signed`
    (state.rs:219-221), stands in for the nonce in that step's digest. -/
def naInnerAt (i : Nat) : Bytes := naNonceAt H init vaddr msg key vn i ++ vn i

/-- Every input the nonce account's creation and its first `n` steps hash: the outer inputs
    `naInputAt 0` to `naInputAt n` and the inner inputs `naInnerAt 0` to
    `naInnerAt (n - 1)`. -/
def naRunInputs (n : Nat) : List Bytes :=
  (List.range (n + 1)).map (naInputAt H init vaddr msg key vn) ++
  (List.range n).map (naInnerAt H init vaddr msg key vn)

end NonceChain

/-- The byte lengths the program fixes for a nonce account's chain: SHA-256 outputs 32
    bytes; the creation input is `"nonce"[5] ‖ address[32] ‖ slot-hash entry[40]`
    (state.rs:132,144,181; see `length_naGenesis`); the vector's address is 32 bytes;
    every message is 32 bytes (advance.rs:146). Next keys and the vector nonces `vn` may
    have any length. -/
structure NaShape (H : Bytes → Bytes) (init vaddr : Bytes) (msg : Nat → Bytes) : Prop where
  hash32 : ∀ x, (H x).length = 32
  init77 : init.length = 77
  vaddr32 : vaddr.length = 32
  msg32 : ∀ i, (msg i).length = 32

section NonceTheorems

variable {H : Bytes → Bytes} {init vaddr : Bytes} {msg key vn : Nat → Bytes}

/-- The first nonce hashes the creation input. -/
theorem naNonceAt_zero : naNonceAt H init vaddr msg key vn 0 = H init := rfl

/-- The nonce account's step `i` installs
    `SHA256(msg i ‖ SHA256(naNonceAt i ‖ vn i) ‖ vaddr ‖ key i)`, the program's digest over
    a nonce account (advance.rs:126-128; state.rs:219-221; scheme.rs:155,161). -/
theorem naNonceAt_succ (i : Nat) :
    naNonceAt H init vaddr msg key vn (i + 1) =
      H (msg i ++ H (naNonceAt H init vaddr msg key vn i ++ vn i) ++ vaddr ++ key i) := rfl

/-- `naInputAt i` is one of the inputs of the first `n` steps when `i ≤ n`. -/
theorem mem_naRunInputs_outer {n i : Nat} (hi : i ≤ n) :
    naInputAt H init vaddr msg key vn i ∈ naRunInputs H init vaddr msg key vn n :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)

/-- `naInnerAt i` is one of the inputs of the first `n` steps when `i < n`. -/
theorem mem_naRunInputs_inner {n i : Nat} (hi : i < n) :
    naInnerAt H init vaddr msg key vn i ∈ naRunInputs H init vaddr msg key vn n :=
  List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

/-- A nonce-account step input is `96 + |next key|` bytes long, never as short as the 77-byte
    creation input. -/
theorem length_naInputAt_succ (hs : NaShape H init vaddr msg) (i : Nat) :
    (naInputAt H init vaddr msg key vn (i + 1)).length = 96 + (key i).length := by
  simp only [naInputAt, List.length_append, hs.msg32, hs.hash32, hs.vaddr32]

/-- **Equal nonce-account nonces mean the same index and the same creation input.** Take two
    nonce-account chains (two lives of one nonce account, or two nonce accounts, of one
    vector or of two), with `NoCollisionOn` over the outer and inner inputs of the first `n₁`
    steps of one and the first `n₂` steps of the other. If nonce `i ≤ n₁` of the first
    equals nonce `j ≤ n₂` of the second, then `i = j` and the two chains have the same
    creation input. The vector nonces `vn₁`, `vn₂` may be anything. -/
theorem na_nonce_eq_chains {init₁ init₂ vaddr₁ vaddr₂ : Bytes}
    {msg₁ key₁ vn₁ msg₂ key₂ vn₂ : Nat → Bytes}
    (hs₁ : NaShape H init₁ vaddr₁ msg₁) (hs₂ : NaShape H init₂ vaddr₂ msg₂) {n₁ n₂ : Nat}
    (hnc : NoCollisionOn H (naRunInputs H init₁ vaddr₁ msg₁ key₁ vn₁ n₁ ++
      naRunInputs H init₂ vaddr₂ msg₂ key₂ vn₂ n₂)) :
    ∀ i j, i ≤ n₁ → j ≤ n₂ →
      naNonceAt H init₁ vaddr₁ msg₁ key₁ vn₁ i = naNonceAt H init₂ vaddr₂ msg₂ key₂ vn₂ j →
      i = j ∧ init₁ = init₂ := by
  intro i
  induction i with
  | zero =>
    intro j _ hj heq
    have hx := hnc _ (List.mem_append_left _ (mem_naRunInputs_outer (Nat.zero_le n₁)))
      _ (List.mem_append_right _ (mem_naRunInputs_outer hj)) heq
    cases j with
    | zero => exact ⟨rfl, hx⟩
    | succ j' =>
      have hl := congrArg List.length hx
      rw [length_naInputAt_succ hs₂] at hl
      simp only [naInputAt, hs₁.init77] at hl
      omega
  | succ i ih =>
    intro j hi hj heq
    have hx := hnc _ (List.mem_append_left _ (mem_naRunInputs_outer hi))
      _ (List.mem_append_right _ (mem_naRunInputs_outer hj)) heq
    cases j with
    | zero =>
      have hl := congrArg List.length hx
      rw [length_naInputAt_succ hs₁] at hl
      simp only [naInputAt, hs₂.init77] at hl
      omega
    | succ j' =>
      simp only [naInputAt, List.append_assoc] at hx
      have h₁ := (List.append_inj hx (by rw [hs₁.msg32, hs₂.msg32])).2
      have h₂ := (List.append_inj h₁ (by rw [hs₁.hash32, hs₂.hash32])).1
      -- The inner inputs `nonce ‖ vector nonce` hash alike, so they are equal.
      have h₃ : H (naInputAt H init₁ vaddr₁ msg₁ key₁ vn₁ i) ++ vn₁ i =
          H (naInputAt H init₂ vaddr₂ msg₂ key₂ vn₂ j') ++ vn₂ j' :=
        hnc _ (List.mem_append_left _ (mem_naRunInputs_inner (by omega)))
          _ (List.mem_append_right _ (mem_naRunInputs_inner (by omega))) h₂
      have h₄ := (List.append_inj h₃ (by rw [hs₁.hash32, hs₂.hash32])).1
      obtain ⟨hij, hinit⟩ := ih j' (by omega) (by omega) h₄
      exact ⟨by omega, hinit⟩

/-- **Within one life, a nonce account's nonce never repeats** (advance.rs:35-37). With
    `NoCollisionOn` over the outer and inner inputs of the life's first `n` steps, the
    nonces `naNonceAt 0`, ..., `naNonceAt n` are pairwise different, whatever the vector
    nonces `vn` were. -/
theorem na_nonce_never_repeats (hs : NaShape H init vaddr msg) {n : Nat}
    (hnc : NoCollisionOn H (naRunInputs H init vaddr msg key vn n)) :
    ∀ i j, i < j → j ≤ n →
      naNonceAt H init vaddr msg key vn i ≠ naNonceAt H init vaddr msg key vn j :=
  fun i j hij hjn heq => by
    have := (na_nonce_eq_chains hs hs hnc.self_append i j (by omega) hjn heq).1
    omega

/-- Within one life of a nonce account, a nonce has one index: `naNonceAt i = naNonceAt j`
    with `i, j ≤ n` gives `i = j`, given `NoCollisionOn` over the outer and inner inputs of
    the first `n` steps. -/
theorem na_nonceAt_inj (hs : NaShape H init vaddr msg) {n : Nat}
    (hnc : NoCollisionOn H (naRunInputs H init vaddr msg key vn n)) {i j : Nat}
    (hi : i ≤ n) (hj : j ≤ n)
    (h : naNonceAt H init vaddr msg key vn i = naNonceAt H init vaddr msg key vn j) :
    i = j :=
  (na_nonce_eq_chains hs hs hnc.self_append i j hi hj h).1

/-- **No replay over a nonce account** (digest level). The nonce account's step `i` accepts
    only a signature over `signed (naNonceAt (i + 1))` (advance.rs:126-128;
    scheme.rs:155-161). Within one life, with
    `NoCollisionOn` over the outer and inner inputs of the first `n` steps, two steps
    `i, j < n` never accept the same digest: `naNonceAt (i + 1) = naNonceAt (j + 1)` gives
    `i = j`. -/
theorem na_no_replay (hs : NaShape H init vaddr msg) {n : Nat}
    (hnc : NoCollisionOn H (naRunInputs H init vaddr msg key vn n)) {i j : Nat}
    (hi : i < n) (hj : j < n)
    (h : naNonceAt H init vaddr msg key vn (i + 1) = naNonceAt H init vaddr msg key vn (j + 1)) :
    i = j := by
  have := na_nonceAt_inj hs hnc (by omega : i + 1 ≤ n) (by omega : j + 1 ≤ n) h
  omega

/-- **Revocation over a nonce account** (digest level; Readme.md:421-422). An authorization
    made over nonce `i ≤ n` of this nonce account's life, while the vector's own nonce was
    `w`, with any 32-byte message `m` and any next key `k`, has digest
    `H (m ‖ H (naNonceAt i ‖ w) ‖ vaddr ‖ k)`. With `NoCollisionOn` over its outer input, its
    inner input `naNonceAt i ‖ w`, and the outer and inner inputs of the life's first `n`
    steps: if that digest is the one the nonce account's step `j < n` accepts
    (`naNonceAt (j + 1)`), then `j = i`, `m = msg i`, `w = vn i` and `k = key i`. So it lands
    at step `i` or not at all, and at step `i` only if the vector's own nonce is still `w`
    and that step ran exactly its message and next key. -/
theorem na_signed_over_nonce_lands_only_there (hs : NaShape H init vaddr msg) {n i j : Nat}
    (hi : i ≤ n) (hj : j < n) {m w k : Bytes} (hm : m.length = 32)
    (hnc : NoCollisionOn H
      ((m ++ H (naNonceAt H init vaddr msg key vn i ++ w) ++ vaddr ++ k) ::
        (naNonceAt H init vaddr msg key vn i ++ w) :: naRunInputs H init vaddr msg key vn n))
    (h : H (m ++ H (naNonceAt H init vaddr msg key vn i ++ w) ++ vaddr ++ k) =
      naNonceAt H init vaddr msg key vn (j + 1)) :
    j = i ∧ m = msg i ∧ w = vn i ∧ k = key i := by
  have hrun : NoCollisionOn H (naRunInputs H init vaddr msg key vn n) :=
    hnc.mono fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  have hx := hnc _ List.mem_cons_self _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (mem_naRunInputs_outer (by omega : j + 1 ≤ n)))) h
  simp only [naInputAt, List.append_assoc] at hx
  obtain ⟨hmm, hx₁⟩ := List.append_inj hx (by rw [hm, hs.msg32])
  obtain ⟨hin, hx₂⟩ := List.append_inj hx₁ (by simp only [hs.hash32])
  have hkk := List.append_cancel_left hx₂
  -- The inner inputs hash alike, so they are equal.
  have h₃ : naNonceAt H init vaddr msg key vn i ++ w =
      H (naInputAt H init vaddr msg key vn j) ++ vn j :=
    hnc _ (List.mem_cons_of_mem _ List.mem_cons_self) _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_naRunInputs_inner hj))) hin
  obtain ⟨hnn, hww⟩ := List.append_inj h₃ (by simp only [naNonceAt, hs.hash32])
  have hij : i = j := na_nonceAt_inj hs hrun hi (by omega) hnn
  subst hij
  exact ⟨rfl, hmm, hww, hkk⟩

/-- **Nonce-account lives with different creation inputs never share a nonce**, the
    chain-level half of "a nonce account closed and created again never holds a nonce it
    held before" (state.rs:155-157; Readme.md:423). Two nonce-account chains with different
    creation inputs never share a nonce, with `NoCollisionOn` over the outer and inner
    inputs of the first `n₁` steps of one and the first `n₂` steps of the other. Two lives of
    one nonce account have different creation inputs when the slot-hash entries they were
    created with differ (state.rs:181). Not here, but in Lifecycle.lean: in the program as it is,
    given different newest entries for different slots, they do
    (`Lifecycle.nonce_creation_inputs_differ`). Bridge.lean applies this theorem to runs
    (`runSteps_na_lives_disjoint`). -/
theorem na_chains_disjoint {init₁ init₂ vaddr₁ vaddr₂ : Bytes}
    {msg₁ key₁ vn₁ msg₂ key₂ vn₂ : Nat → Bytes}
    (hs₁ : NaShape H init₁ vaddr₁ msg₁) (hs₂ : NaShape H init₂ vaddr₂ msg₂)
    (hinit : init₁ ≠ init₂) {n₁ n₂ : Nat}
    (hnc : NoCollisionOn H (naRunInputs H init₁ vaddr₁ msg₁ key₁ vn₁ n₁ ++
      naRunInputs H init₂ vaddr₂ msg₂ key₂ vn₂ n₂)) :
    ∀ i j, i ≤ n₁ → j ≤ n₂ →
      naNonceAt H init₁ vaddr₁ msg₁ key₁ vn₁ i ≠ naNonceAt H init₂ vaddr₂ msg₂ key₂ vn₂ j :=
  fun i j hi hj heq => hinit (na_nonce_eq_chains hs₁ hs₂ hnc i j hi hj heq).2

/-- **Different nonce accounts never share a nonce.** Two nonce accounts at different 32-byte
    addresses `a ≠ b`, created from `naGenesis a ea` and `naGenesis b eb`, never hold the same
    nonce, with `NoCollisionOn` over the outer and inner inputs of the first `nA` steps of
    one and the first `nB` steps of the other. In particular they never accept the same
    digest (indices `i + 1` and `j + 1`). Their digests do not name the nonce account
    (advance.rs:126-127); its address enters through the creation input (state.rs:181). -/
theorem na_no_cross_account_replay {a b ea eb vaddrA vaddrB : Bytes}
    {msgA keyA vnA msgB keyB vnB : Nat → Bytes}
    (hsA : NaShape H (naGenesis a ea) vaddrA msgA) (hsB : NaShape H (naGenesis b eb) vaddrB msgB)
    (ha : a.length = 32) (hb : b.length = 32) (hab : a ≠ b) {nA nB : Nat}
    (hnc : NoCollisionOn H (naRunInputs H (naGenesis a ea) vaddrA msgA keyA vnA nA ++
      naRunInputs H (naGenesis b eb) vaddrB msgB keyB vnB nB)) :
    ∀ i j, i ≤ nA → j ≤ nB →
      naNonceAt H (naGenesis a ea) vaddrA msgA keyA vnA i ≠
        naNonceAt H (naGenesis b eb) vaddrB msgB keyB vnB j :=
  na_chains_disjoint hsA hsB
    (fun h => hab (naGenesis_inj (by rw [ha, hb]) h).1) hnc

end NonceTheorems

/-! ## The vector's own nonce and its nonce accounts together -/

/-- What a key signs over for the vector at `addr` while the vector's own nonce is `v`
    (advance.rs:124-133): `v` itself, or, over a nonce account whose nonce is `na`,
    `H (na ‖ v)` (`NonceAccount::signed`, state.rs:219-221). -/
def overNonce (H : Bytes → Bytes) (v : Bytes) : Option Bytes → Bytes
  | none => v
  | some na => H (na ++ v)

theorem overNonce_none (H : Bytes → Bytes) (v : Bytes) : overNonce H v none = v := rfl

/-- Over a nonce account, `overNonce` is the model's `signedNonce`. -/
theorem overNonce_some (C : Crypto) (na v : Bytes) :
    overNonce C.hash v (some na) = signedNonce C na v := rfl

/-- Hash lemma: if the inputs `na ‖ v` and `na' ‖ v'` are collision-free (`NoCollisionOn`
    over the two), hash alike, and `na`, `na'` have the same length, then `na = na'` and
    `v = v'`. A signed nonce `SHA256(nonce account's nonce ‖ vector's nonce)`
    (state.rs:219-221) therefore fixes both halves; `cancel_everything` uses this. -/
theorem signedNonce_pins_vector_nonce {H : Bytes → Bytes} {na v na' v' : Bytes}
    (hnc : NoCollisionOn H [na ++ v, na' ++ v']) (hlen : na.length = na'.length)
    (h : H (na ++ v) = H (na' ++ v')) : na = na' ∧ v = v' :=
  List.append_inj (hnc _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self) h) hlen

/-- Hash lemma: a 64-byte input `na ‖ v` (two 32-byte halves) and an input `x` of any other
    length, both in a collision-free `S`, never hash alike. Every other input the chains
    hash has another length: 72-byte vector creation inputs, 77-byte nonce-account creation
    inputs and step inputs of at least 96 bytes. So a signed nonce (state.rs:219-221) is
    never a vector nonce or a nonce-account nonce made from such an input in `S`. -/
theorem signedNonce_ne_accountNonce {H : Bytes → Bytes} {S : List Bytes} {na v x : Bytes}
    (hnc : NoCollisionOn H S) (h₁ : na ++ v ∈ S) (h₂ : x ∈ S)
    (hna : na.length = 32) (hv : v.length = 32) (hx : x.length ≠ 64) :
    H (na ++ v) ≠ H x := by
  intro h
  have := congrArg List.length (hnc _ h₁ _ h₂ h)
  simp only [List.length_append, hna, hv] at this
  omega

section Cancel

variable {H : Bytes → Bytes} {init addr : Bytes} {msg key : Nat → Bytes}

/-- **Cancel everything** (Readme.md:422; state.rs:151-153; advance.rs:35-37), digest level.
    Take an authorization of the vector at `addr` made when the vector's own nonce was
    `nonceAt i`, over `o` (`none`: the vector's own nonce; `some na`: a nonce account whose
    nonce was the 32-byte `na`), with 32-byte message `m` and next key `k`; its digest is
    `H (m ‖ overNonce (nonceAt i) o ‖ addr ‖ k)`. Take a second one, for instance the digest
    a step accepts, at `nonceAt j` with `o'`, `m'`, `k'`, where `i, j ≤ n`. With
    `NoCollisionOn` over both outer inputs, their inner inputs (`na ‖ nonceAt i` when
    `o = some na`, `na' ‖ nonceAt j` when `o' = some na'`) and the inputs of the vector's
    first `n` own-nonce steps: if the two digests are equal, then `i = j`, `o = o'`,
    `m = m'` and `k = k'`. So the authorization is accepted only where the vector's own
    nonce is `nonceAt i`: once the own nonce has moved to `nonceAt j` with `j ≠ i`, no
    acceptance there matches it. It is accepted only over the same nonce-account nonce
    (or over the own nonce if it was made over the own nonce), so one made over a nonce
    account never lands over the vector's own nonce and the other way round, and only with
    the same message and next key. `cancel_everything_nonce_accounts` turns `o = o'` into
    the same nonce account. -/
theorem cancel_everything (hs : Shape H init addr msg) {n i j : Nat} (hi : i ≤ n) (hj : j ≤ n)
    {o o' : Option Bytes} {m k m' k' : Bytes} (hm : m.length = 32) (hm' : m'.length = 32)
    (ho : ∀ na, o = some na → na.length = 32) (ho' : ∀ na, o' = some na → na.length = 32)
    (hnc : NoCollisionOn H
      ([m ++ overNonce H (nonceAt H init addr msg key i) o ++ addr ++ k,
        m' ++ overNonce H (nonceAt H init addr msg key j) o' ++ addr ++ k'] ++
       (o.toList.map (· ++ nonceAt H init addr msg key i) ++
        o'.toList.map (· ++ nonceAt H init addr msg key j)) ++
       runInputs H init addr msg key n))
    (h : H (m ++ overNonce H (nonceAt H init addr msg key i) o ++ addr ++ k) =
      H (m' ++ overNonce H (nonceAt H init addr msg key j) o' ++ addr ++ k')) :
    i = j ∧ o = o' ∧ m = m' ∧ k = k' := by
  have hrun : NoCollisionOn H (runInputs H init addr msg key n) :=
    hnc.mono fun _ hx => List.mem_append_right _ hx
  have hx := hnc _ (by simp) _ (by simp) h
  simp only [List.append_assoc] at hx
  have hov : ∀ v (oo : Option Bytes), v.length = 32 → (overNonce H v oo).length = 32 := by
    intro v oo hv; cases oo <;> simp [overNonce, hv, hs.hash32]
  have hn32 : ∀ a, (nonceAt H init addr msg key a).length = 32 := fun _ => hs.hash32 _
  obtain ⟨hmm, hx₁⟩ := List.append_inj hx (by rw [hm, hm'])
  obtain ⟨hon, hx₂⟩ := List.append_inj hx₁ (by rw [hov _ _ (hn32 i), hov _ _ (hn32 j)])
  have hkk : k = k' := List.append_cancel_left hx₂
  -- Equal own nonces have equal indices.
  have idx : nonceAt H init addr msg key i = nonceAt H init addr msg key j → i = j :=
    nonceAt_inj hs hrun hi hj
  -- A signed nonce (64-byte input) is never an own nonce (72 or at least 96 bytes).
  have mix : ∀ {a b : Nat} {na : Bytes}, a ≤ n → na.length = 32 →
      na ++ nonceAt H init addr msg key b ∈
        o.toList.map (· ++ nonceAt H init addr msg key i) ++
        o'.toList.map (· ++ nonceAt H init addr msg key j) →
      nonceAt H init addr msg key a ≠ H (na ++ nonceAt H init addr msg key b) := by
    intro a b na ha hna hmem he
    exact signedNonce_ne_accountNonce hnc
      (List.mem_append_left _ (List.mem_append_right _ hmem))
      (List.mem_append_right _ (mem_runInputs ha)) hna (hn32 b)
      (by rcases length_inputAt (key := key) hs a with h72 | h96 <;> omega) he.symm
  cases o with
  | none =>
    cases o' with
    | none => exact ⟨idx hon, rfl, hmm, hkk⟩
    | some na' => exact absurd hon (mix hi (ho' na' rfl) (by simp))
  | some na =>
    cases o' with
    | none => exact absurd hon.symm (mix hj (ho na rfl) (by simp))
    | some na' =>
      obtain ⟨hna, hvn⟩ := signedNonce_pins_vector_nonce
        (hnc.mono fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> simp)
        (by rw [ho na rfl, ho' na' rfl]) hon
      exact ⟨idx hvn, by rw [hna], hmm, hkk⟩

/-- **The digest fixes which nonce account.** `cancel_everything` for two authorizations of
    the vector at `addr` over nonce accounts: one over nonce `p ≤ nA` of a life of the nonce
    account at `a` (created from `naGenesis a ea`), made when the vector's own nonce was
    `nonceAt i`; the other over nonce `q ≤ nB` of a life of the nonce account at `b`
    (created from `naGenesis b eb`), at `nonceAt j`; `i, j ≤ n`. With `NoCollisionOn` over
    both outer inputs, both inner inputs, the inputs of the vector's first `n` own-nonce
    steps and the outer and inner inputs of the two nonce accounts' first `nA` and `nB`
    steps: if the two digests are equal, then `i = j`, `a = b`, `ea = eb`, `p = q`, `m = m'`
    and `k = k'`. -/
theorem cancel_everything_nonce_accounts (hs : Shape H init addr msg)
    {a b ea eb : Bytes} {msgA keyA vnA msgB keyB vnB : Nat → Bytes}
    (hsA : NaShape H (naGenesis a ea) addr msgA) (hsB : NaShape H (naGenesis b eb) addr msgB)
    (ha : a.length = 32) (hb : b.length = 32)
    {n nA nB i j p q : Nat} (hi : i ≤ n) (hj : j ≤ n) (hp : p ≤ nA) (hq : q ≤ nB)
    {m k m' k' : Bytes} (hm : m.length = 32) (hm' : m'.length = 32)
    (hnc : NoCollisionOn H
      ([m ++ H (naNonceAt H (naGenesis a ea) addr msgA keyA vnA p ++
            nonceAt H init addr msg key i) ++ addr ++ k,
        m' ++ H (naNonceAt H (naGenesis b eb) addr msgB keyB vnB q ++
            nonceAt H init addr msg key j) ++ addr ++ k',
        naNonceAt H (naGenesis a ea) addr msgA keyA vnA p ++ nonceAt H init addr msg key i,
        naNonceAt H (naGenesis b eb) addr msgB keyB vnB q ++ nonceAt H init addr msg key j] ++
       runInputs H init addr msg key n ++
       naRunInputs H (naGenesis a ea) addr msgA keyA vnA nA ++
       naRunInputs H (naGenesis b eb) addr msgB keyB vnB nB))
    (h : H (m ++ H (naNonceAt H (naGenesis a ea) addr msgA keyA vnA p ++
            nonceAt H init addr msg key i) ++ addr ++ k) =
      H (m' ++ H (naNonceAt H (naGenesis b eb) addr msgB keyB vnB q ++
            nonceAt H init addr msg key j) ++ addr ++ k')) :
    i = j ∧ a = b ∧ ea = eb ∧ p = q ∧ m = m' ∧ k = k' := by
  obtain ⟨hij, ho, hmm, hkk⟩ := cancel_everything (H := H) (o := some _) (o' := some _) hs hi hj
    hm hm' (fun _ h => by cases h; exact hsA.hash32 _) (fun _ h => by cases h; exact hsB.hash32 _)
    (hnc.mono fun x hx => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Option.toList_some,
        List.map_cons, List.map_nil, overNonce] at hx ⊢
      rcases hx with ((rfl | rfl) | (rfl | rfl)) | hx <;> simp_all)
    h
  have hna : NoCollisionOn H (naRunInputs H (naGenesis a ea) addr msgA keyA vnA nA ++
      naRunInputs H (naGenesis b eb) addr msgB keyB vnB nB) :=
    hnc.mono fun _ hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (List.mem_append_right _ hx)
      · exact List.mem_append_right _ hx
  have hpq := na_nonce_eq_chains hsA hsB hna p q hp hq (Option.some.inj ho)
  obtain ⟨hab, he⟩ := naGenesis_inj (by rw [ha, hb]) hpq.2
  exact ⟨hij, hab, he, hpq.1, hmm, hkk⟩

end Cancel

end VectorModel

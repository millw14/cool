/-
  VectorModel.Bridge: the model's runs follow `Chain.lean`'s hash chains, and, when a run's
  verifications are no forgeries, what a run accepted is what the key's holder signed.

  Rust paths are as in `Model.lean`: handlers in `programs/vector/src/instructions/`, other
  `.rs` files in `programs/vector/src/`, and `Readme.md` relative to the repository root of
  Blueshift's Vector at f806f6c.

  `Chain.lean` proves its theorems about two recurrences, `inputAt`/`nonceAt` (a vector
  account's own nonce) and `naInputAt`/`naNonceAt` (a nonce account's), whose messages, next keys
  and vector nonces are free parameters. This file ties them to the model's semantics
  (`advanceEntry`, `advance`, `execTx`), and states the absence of forgeries as an explicit
  hypothesis about the run.

  ## Runs

  A run is a list of `SignerStep`s, each an entry with the message and slot of its `Advance`,
  executed by `runSteps` (`advanceEntry` on each in turn). A successful `Advance`
  (`advance_runSteps`), sequence of `Advance`s each with its own message
  (`runAdvances_runSteps`), committed transaction (`execTx_runSteps`) or sequence of committed
  transactions (`runTxs_runSteps`) is a successful run of its signer steps, from the same state to
  the same state. The run-level theorems speak about such a run and about the states its prefixes
  reach (`runSteps C (r.take p) st = .ok t`), which are the states the program passed through. In
  them the chains' messages, next keys and vector nonces are read off the run (`ownMsg`, `ownKey`;
  `naMsg`, `naKey`, `naVn`), never chosen freely. The one-entry and one-`Advance` lemmas instead
  take a chain as a parameter, with hypotheses tying its current link, message and next key to
  the entries.

  ## (a) Projection onto the chains

  * One entry: over its vector's own nonce it takes that nonce one link along `nonceAt`
    (`advanceEntry_own_chain`); every other entry leaves it alone
    (`advanceEntry_keeps_own_nonce`); over a nonce account it takes the nonce account one link
    along `naNonceAt`, with the vector's own nonce as that link's vector nonce
    (`advanceEntry_na_chain`).
  * One `Advance`: an account listed several times takes as many consecutive links, all with the
    `Advance`'s message (`advance_follows_chain`).
  * A run, from a state where the vector `a`'s own nonce is `C.hash init`: after the first `p`
    steps it is link `ownCount a r p` (`runSteps_own_nonce_at`), and each own-nonce step hashed
    exactly the chain's next input and verified a signature over `signed` of the next link
    (`own_input_at`, `runSteps_own_step`). The same for a nonce account whose nonce starts as
    `C.hash init` (`runSteps_na_nonce_at`, `na_input_at`, `runSteps_na_step`), and for sequences
    of `Advance`s and of transactions (`runAdvances_own_nonce_at`, `runTxs_own_nonce`).
  * For a run that succeeds, with the program's lengths (`ownShape`, `naShape`: SHA-256 outputs,
    messages and addresses of 32 bytes; a 72-byte vector or 77-byte nonce-account creation input)
    and `NoCollisionOn` over the inputs the run hashed for that chain (`ownInputs`, `naInputs`;
    `mem_ownInputs` and `mem_naInputs` show they hold nothing else):
    - the own nonce never comes back once it has moved (`runSteps_own_nonce_never_repeats`,
      `runSteps_own_nonce_moves`, `runAdvances_own_nonce_never_repeats`), and no two own-nonce
      steps verify a signature over the same bytes (`runSteps_own_no_replay`);
    - the same for a nonce account (`runSteps_na_nonce_never_repeats`,
      `runSteps_na_nonce_moves`, `runSteps_na_no_replay`).
  * Two lives: two successful runs whose chains start from different creation inputs never hold
    the same nonce at any point (`runSteps_lives_disjoint`, `runSteps_na_lives_disjoint`).
  * XMSS: along a successful run, while no step changes the vector's key, the leaves its steps
    sign at strictly increase (`runSteps_xmss_leaves_increase`, `schemes/xmss.rs:16-18`).

  ## (b) What a key holder signed

  The hypothesis is that the run contains no forgery: the message a step verified a signature
  over is one the key's holder signed. Per entry it is a hypothesis `hlog` on that one message;
  per run it is `RunSignedOnly`, over every verification the run made under one key. Its global
  form, `IdealVerifier` (every message any signature verifies over is logged), holds for no real
  scheme (`not_idealVerifier_of_complete`), and is kept only as a sufficient condition for
  stand-in verifiers. With `log = signedLog C X` (`"vector:" ‖ SHA256(x)` for each input `x` the
  holder signed) and `NoCollisionOn` over `X` and the step's own input, a successful entry's
  input is in `X` (`own_step_signed`, `nonce_step_signed`): the holder signed exactly that
  message, over exactly that nonce or signed nonce, for exactly that address and next key
  (`own_step_signed_auth`, `nonce_step_signed_auth`; over a nonce account, with its inner inputs
  in `NoCollisionOn`, also exactly that nonce-account nonce and own nonce,
  `nonce_step_signed_pins`). At run level, for a holder who signed any authorizations (orphaned
  pre-signed branches and other lives included), each step accepted one of them made over the
  nonce it was at in this run (`runSteps_own_accepts_auth`, `runSteps_na_accepts_auth`), so one
  made over a nonce the run never reaches is never accepted; and a transaction pre-signed over
  the nonce another would install lands only after that other one ran
  (`runSteps_presigned_after_first`). `signed_input_mem_multi` is where the `"vector:"` prefix
  does work: for a key also used outside Vector.

  ## (c) Cancel everything

  `runSteps_cancel_everything` applies `Chain.lean`'s `cancel_everything` to a run that
  succeeds: with the program's lengths and `NoCollisionOn` over the inputs involved, an
  authorization made at link `i` of a vector's own chain, over its own nonce or over a nonce
  account, has the digest that a step for that vector signs over only where the own nonce is link
  `i`, over the same nonce-account nonce (or the own nonce), with the same message and next key.
  `runSteps_cancelled`: once an own-nonce step has run after the point where the authorization
  was made, no later step for that vector has its digest. `runSteps_accepts_current_auth`
  combines this with (b) for a holder whose every authorization was made on this run's chain:
  then the step hashed exactly the input of one made at the current link. That hypothesis
  excludes a holder who also signed off the chain; (b)'s run-level theorems do not need it.

  ## Examples

  `BridgeExamples` runs both chains with a stand-in hash and verifier, discharges every
  hypothesis of `runSteps_own_no_replay` and `runSteps_na_no_replay` (so they are not vacuous),
  and checks `NoCollisionOn` by `decide`. With a verifier that accepts a signature over every
  message, which is therefore an `IdealVerifier` for no log, it discharges every hypothesis of
  `runSteps_own_accepts_auth` (with a log that holds an orphaned branch) and of
  `runSteps_accepts_current_auth`, `RunSignedOnly` included.

  ## What this file does not do

  * `message` is whatever the run's `Advance`s carry. Nothing here says which bytes it covers;
    the theorems only assume that every message is 32 bytes. `VectorModel/Binding.lean` computes
    the first `Advance`'s message from a transaction's bytes and binds it to them.
  * A run is one life of its accounts: the model has no `Initialize`, `Withdraw` or `Close`
    (`VectorModel/Lifecycle.lean` models them). That a chain starts at `C.hash init` is a
    hypothesis about the run's starting state, not derived from a creation here;
    `Lifecycle.stateAt_own_nonce` does that for a life of a lifecycle run.
  * SHA-256 is assumed only to output 32 bytes and to have no collision among the finitely many
    inputs a statement lists. It is never assumed injective.
  * No forgery is a hypothesis about the run's own verifications, which unforgeability (EUF-CMA)
    and the holder keeping the key make overwhelmingly likely for a run an efficient adversary
    produces. It is never derived, and is not a property of the model's `verify`.
  * Nothing here relates two different nonce accounts, or two vectors, at run level (`Chain.lean`
    does at chain level: `na_no_cross_account_replay`, `no_cross_account_replay`).
-/
import VectorModel.Model
import VectorModel.Chain
import VectorModel.Theorems

namespace VectorModel

/-! ## Signed bytes -/

/-- `signed` (`scheme.rs:19-26`) is injective: `"vector:" ‖ d` fixes `d`. -/
theorem signed_injective {d d' : Bytes} (h : signed d = signed d') : d = d' :=
  List.append_cancel_left h

/-! ## Runs of signer steps -/

/-- One signer of one `Advance` as a run executes it: the `Advance`'s message and slot, and
    the entry (`advance.rs:110-133`). -/
structure SignerStep where
  message : Bytes
  slot : Nat
  entry : Entry

/-- Run signer steps in order from `st`, `advanceEntry` on each, stopping at the first
    error. -/
def runSteps (C : Crypto) (r : List SignerStep) (st : State) : Except Err State :=
  r.foldlM (fun t s => advanceEntry C s.message s.slot t s.entry) st

section Runs

variable {C : Crypto}

theorem runSteps_nil {st st' : State} : runSteps C [] st = .ok st' ↔ st' = st := by
  simp only [runSteps, List.foldlM_nil]
  constructor
  · intro h; cases h; rfl
  · intro h; subst h; rfl

theorem runSteps_cons {s : SignerStep} {r : List SignerStep} {st st' : State} :
    runSteps C (s :: r) st = .ok st' ↔
      ∃ s₁, advanceEntry C s.message s.slot st s.entry = .ok s₁ ∧ runSteps C r s₁ = .ok st' := by
  simp only [runSteps, List.foldlM_cons]
  cases advanceEntry C s.message s.slot st s.entry with
  | error e => simp [bind, Except.bind]
  | ok s₁ => simp [bind, Except.bind]

theorem runSteps_append {r₁ r₂ : List SignerStep} {st st' : State} :
    runSteps C (r₁ ++ r₂) st = .ok st' ↔ ∃ s, runSteps C r₁ st = .ok s ∧ runSteps C r₂ s = .ok st' := by
  induction r₁ generalizing st with
  | nil =>
    simp only [List.nil_append, runSteps_nil]
    constructor
    · intro h; exact ⟨st, rfl, h⟩
    · rintro ⟨s, rfl, h⟩; exact h
  | cons x r₁ ih =>
    simp only [List.cons_append, runSteps_cons, ih]
    constructor
    · rintro ⟨s₁, h₁, s, h₂, h₃⟩; exact ⟨s, ⟨s₁, h₁, h₂⟩, h₃⟩
    · rintro ⟨s, ⟨s₁, h₁, h₂⟩, h₃⟩; exact ⟨s₁, h₁, s, h₂, h₃⟩

/-- A run that succeeds succeeds on each of its prefixes. -/
theorem runSteps_take {r : List SignerStep} {st st' : State} (h : runSteps C r st = .ok st')
    (p : Nat) : ∃ s, runSteps C (r.take p) st = .ok s := by
  rw [← List.take_append_drop p r] at h
  obtain ⟨s, hs, -⟩ := runSteps_append.mp h
  exact ⟨s, hs⟩

/-- **The state before step `p`.** If a run succeeds, its first `p` steps reach some state `t`
    and step `p` succeeds from `t`. -/
theorem runSteps_ok_at {r : List SignerStep} {st st' : State} (h : runSteps C r st = .ok st')
    {p : Nat} {s : SignerStep} (hp : r[p]? = some s) :
    ∃ t t', runSteps C (r.take p) st = .ok t ∧ advanceEntry C s.message s.slot t s.entry = .ok t' :=
  foldlM_ok_at h p s hp

/-- Runs are deterministic. -/
theorem runSteps_det {r : List SignerStep} {st s₁ s₂ : State} (h₁ : runSteps C r st = .ok s₁)
    (h₂ : runSteps C r st = .ok s₂) : s₁ = s₂ := by
  rw [h₁] at h₂; cases h₂; rfl

end Runs

/-! ### Advances and transactions as runs -/

/-- The signer steps of one `Advance` (`advance.rs:110-133`): its entries in order, each with
    the `Advance`'s message and slot. -/
def advanceSteps (slot : Nat) (m : Bytes) (es : List Entry) : List SignerStep :=
  es.map fun e => ⟨m, slot, e⟩

/-- One `Advance`, as a sequence of them takes it: its slot, `valid_until`, message and
    entries. -/
structure AdvanceCall where
  slot : Nat
  validUntil : Nat
  message : Bytes
  entries : List Entry

/-- Run `Advance`s in order, each with its own slot and message, stopping at the first
    error. -/
def runAdvances (C : Crypto) (cs : List AdvanceCall) (st : State) : Except Err State :=
  cs.foldlM (fun t c => advance C c.slot c.validUntil c.message c.entries t) st

/-- The signer steps of a sequence of `Advance`s: each one's entries with that `Advance`'s own
    message and slot. -/
def callSteps (cs : List AdvanceCall) : List SignerStep :=
  cs.flatMap fun c => advanceSteps c.slot c.message c.entries

/-- The signer steps of one instruction of a transaction run in slot `slot` with message `m`:
    an `Advance`'s entries; none for a `Passthrough` or `.other`, which change no account in
    the model. -/
def ixSteps (slot : Nat) (m : Bytes) : Ix → List SignerStep
  | .advance _ es => advanceSteps slot m es
  | _ => []

/-- The signer steps of a transaction: those of its `Advance`s, in order, all with the
    transaction's one `message` (see `Model.lean`'s header). -/
def txSteps (slot : Nat) (m : Bytes) (ixs : List Ix) : List SignerStep :=
  ixs.flatMap (ixSteps slot m)

/-- One committed transaction of a sequence: its slot, message and instructions. -/
structure TxCall where
  slot : Nat
  message : Bytes
  ixs : List Ix

/-- Run transactions in order, stopping at the first that does not commit. -/
def runTxs (C : Crypto) (ts : List TxCall) (st : State) : Except Err State :=
  ts.foldlM (fun t x => execTx C x.slot x.message x.ixs t) st

/-- The signer steps of a sequence of transactions. -/
def txsSteps (ts : List TxCall) : List SignerStep :=
  ts.flatMap fun x => txSteps x.slot x.message x.ixs

section Lift

variable {C : Crypto}

/-- **A successful `Advance` is a successful run of its signer steps**, from the same state to
    the same state. -/
theorem advance_runSteps {slot vu : Nat} {m : Bytes} {es : List Entry} {st st' : State}
    (h : advance C slot vu m es st = .ok st') : runSteps C (advanceSteps slot m es) st = .ok st' := by
  unfold runSteps advanceSteps
  rw [List.foldlM_map]
  exact (advance_ok h).2.2

/-- **A successful sequence of `Advance`s is a successful run of their signer steps.** -/
theorem runAdvances_runSteps : ∀ {cs : List AdvanceCall} {st st' : State},
    runAdvances C cs st = .ok st' → runSteps C (callSteps cs) st = .ok st'
  | [], st, st', h => by
    simp only [runAdvances, List.foldlM_nil] at h
    cases h
    exact runSteps_nil.mpr rfl
  | c :: cs, st, st', h => by
    simp only [runAdvances, List.foldlM_cons] at h
    cases h₁ : advance C c.slot c.validUntil c.message c.entries st with
    | error e => rw [h₁] at h; cases h
    | ok s₁ =>
      rw [h₁] at h
      simp only [callSteps, List.flatMap_cons]
      exact runSteps_append.mpr ⟨s₁, advance_runSteps h₁, runAdvances_runSteps h⟩

/-- A successful run of instructions is a successful run of their `Advance`s' signer steps. -/
theorem execFrom_runSteps {slot : Nat} {m : Bytes} {ixs : List Ix} :
    ∀ {rest : List Ix} {k : Nat} {st st' : State}, execFrom C slot m ixs k rest st = .ok st' →
      runSteps C (rest.flatMap (ixSteps slot m)) st = .ok st'
  | [], _, st, st', h => by
    simp only [execFrom] at h
    cases h
    exact runSteps_nil.mpr rfl
  | ix :: rest, k, st, st', h => by
    simp only [execFrom] at h
    split at h
    · rename_i s₁ hix
      rw [List.flatMap_cons]
      refine runSteps_append.mpr ⟨s₁, ?_, execFrom_runSteps h⟩
      cases ix with
      | advance vu es =>
        simp only [execIx] at hix
        exact advance_runSteps hix
      | passthrough sg =>
        have := execIx_eq_of_not_advance (fun _ _ h => by cases h) hix
        subst this
        exact runSteps_nil.mpr rfl
      | other =>
        have := execIx_eq_of_not_advance (fun _ _ h => by cases h) hix
        subst this
        exact runSteps_nil.mpr rfl
    · cases h

/-- **A committed transaction is a successful run of its `Advance`s' signer steps**, from the
    same state to the same state. -/
theorem execTx_runSteps {slot : Nat} {m : Bytes} {ixs : List Ix} {st st' : State}
    (h : execTx C slot m ixs st = .ok st') : runSteps C (txSteps slot m ixs) st = .ok st' :=
  execFrom_runSteps h

/-- **A sequence of committed transactions is a successful run of their signer steps.** -/
theorem runTxs_runSteps : ∀ {ts : List TxCall} {st st' : State},
    runTxs C ts st = .ok st' → runSteps C (txsSteps ts) st = .ok st'
  | [], st, st', h => by
    simp only [runTxs, List.foldlM_nil] at h
    cases h
    exact runSteps_nil.mpr rfl
  | x :: ts, st, st', h => by
    simp only [runTxs, List.foldlM_cons] at h
    cases h₁ : execTx C x.slot x.message x.ixs st with
    | error e => rw [h₁] at h; cases h
    | ok s₁ =>
      rw [h₁] at h
      simp only [txsSteps, List.flatMap_cons]
      exact runSteps_append.mpr ⟨s₁, execTx_runSteps h₁, runTxs_runSteps h⟩

end Lift

/-! ## The vector's own nonce along a run -/

/-- Whether `s` advances `a` over `a`'s own nonce: an entry for `a` with no nonce account
    (`advance.rs:130-132`). -/
def SignerStep.isOwn (a : Bytes) (s : SignerStep) : Bool :=
  decide (s.entry.vector = a) && s.entry.nonceAcct.isNone

theorem SignerStep.isOwn_iff {a : Bytes} {s : SignerStep} :
    s.isOwn a = true ↔ s.entry.vector = a ∧ s.entry.nonceAcct = none := by
  simp [SignerStep.isOwn, Option.isNone_iff_eq_none]

/-- The steps of `r` over `a`'s own nonce, in order. -/
def ownSteps (a : Bytes) (r : List SignerStep) : List SignerStep := r.filter (SignerStep.isOwn a)

/-- How many of the first `p` steps of `r` are over `a`'s own nonce. -/
def ownCount (a : Bytes) (r : List SignerStep) (p : Nat) : Nat := (ownSteps a (r.take p)).length

/-- `a`'s own nonce after the steps `r`, from `n`, as a successful run moves it: each step over
    `a`'s own nonce installs `SHA256(message ‖ nonce ‖ a ‖ next key)` (`scheme.rs:155-161`), and
    no other step moves it (`runSteps_own_nonce`). -/
def ownNonceAfter (H : Bytes → Bytes) (a n : Bytes) (r : List SignerStep) : Bytes :=
  (ownSteps a r).foldl (fun n s => H (s.message ++ n ++ a ++ s.entry.nextKey)) n

/-- 32 zero bytes. -/
def zero32 : Bytes := List.replicate 32 0

/-- The message of `a`'s own-nonce step number `i` in the run `r`. Past `a`'s last own-nonce
    step it is `zero32`. No conclusion below depends on that value: the chain links and inputs
    they use stop at `(ownSteps a r).length`. It is 32 bytes so that `Shape`'s message-length
    field, stated for every index, holds (`ownShape`). -/
def ownMsg (a : Bytes) (r : List SignerStep) (i : Nat) : Bytes :=
  ((ownSteps a r)[i]?.map SignerStep.message).getD zero32

/-- The next key of `a`'s own-nonce step number `i` in `r` (empty past the last one). -/
def ownKey (a : Bytes) (r : List SignerStep) (i : Nat) : Bytes :=
  ((ownSteps a r)[i]?.map fun s => s.entry.nextKey).getD []

/-- The inputs of `a`'s own-nonce chain in the run `r`: its creation input `init`, then the
    chain input of each of `a`'s own-nonce steps of `r`, which is exactly the bytes that step
    hashes (`mem_ownInputs`, `own_input_at`). -/
def ownInputs (H : Bytes → Bytes) (init a : Bytes) (r : List SignerStep) : List Bytes :=
  runInputs H init a (ownMsg a r) (ownKey a r) (ownSteps a r).length

section Own

variable {C : Crypto}

theorem ownSteps_cons (a : Bytes) (s : SignerStep) (r : List SignerStep) :
    ownSteps a (s :: r) = if s.isOwn a then s :: ownSteps a r else ownSteps a r := by
  unfold ownSteps
  rw [List.filter_cons]

theorem ownSteps_append (a : Bytes) (r₁ r₂ : List SignerStep) :
    ownSteps a (r₁ ++ r₂) = ownSteps a r₁ ++ ownSteps a r₂ :=
  List.filter_append _ _

theorem ownSteps_take_drop (a : Bytes) (r : List SignerStep) (p : Nat) :
    ownSteps a r = ownSteps a (r.take p) ++ ownSteps a (r.drop p) := by
  rw [← ownSteps_append, List.take_append_drop]

theorem ownCount_le (a : Bytes) (r : List SignerStep) (p : Nat) :
    ownCount a r p ≤ (ownSteps a r).length := by
  rw [ownSteps_take_drop a r p, List.length_append]
  unfold ownCount
  omega

theorem ownCount_mono (a : Bytes) (r : List SignerStep) {p q : Nat} (h : p ≤ q) :
    ownCount a r p ≤ ownCount a r q := by
  unfold ownCount
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, ownSteps_append, List.length_append]
  omega

/-- A step over `a`'s own nonce at index `i` adds one to the count. -/
theorem ownCount_succ_of_own {a : Bytes} {r : List SignerStep} {i : Nat} {s : SignerStep}
    (hi : r[i]? = some s) (hs : s.isOwn a = true) : ownCount a r (i + 1) = ownCount a r i + 1 := by
  unfold ownCount
  rw [List.take_add_one, hi, ownSteps_append]
  simp [ownSteps, hs]

/-- The step at index `p` of `r`, when it is over `a`'s own nonce, is `a`'s own-nonce step
    number `ownCount a r p`. -/
theorem ownSteps_at {a : Bytes} {r : List SignerStep} {p : Nat} {s : SignerStep}
    (hp : r[p]? = some s) (hs : s.isOwn a = true) : (ownSteps a r)[ownCount a r p]? = some s := by
  obtain ⟨hlen, hps⟩ := List.getElem?_eq_some_iff.mp hp
  rw [ownSteps_take_drop a r p, List.drop_eq_getElem_cons hlen, hps, ownSteps_cons, ite_eq_left hs]
  unfold ownCount
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem ownMsg_of_lt {a : Bytes} {r : List SignerStep} {p t : Nat}
    (ht : t < (ownSteps a (r.take p)).length) :
    ownMsg a r t = (ownSteps a (r.take p))[t].message ∧
      ownKey a r t = (ownSteps a (r.take p))[t].entry.nextKey := by
  have h : (ownSteps a r)[t]? = some (ownSteps a (r.take p))[t] := by
    rw [ownSteps_take_drop a r p, List.getElem?_append_left ht, List.getElem?_eq_getElem ht]
  simp [ownMsg, ownKey, h]

theorem ownMsg_at {a : Bytes} {r : List SignerStep} {p : Nat} {s : SignerStep}
    (hp : r[p]? = some s) (hs : s.isOwn a = true) :
    ownMsg a r (ownCount a r p) = s.message ∧ ownKey a r (ownCount a r p) = s.entry.nextKey := by
  have h := ownSteps_at hp hs
  simp [ownMsg, ownKey, h]

/-- **One step and `a`'s own nonce.** A step that succeeds from a state holding a vector account
    `v` at `a` leaves a vector account at `a` whose nonce is
    `SHA256(message ‖ v.nonce ‖ a ‖ next key)` if the step is over `a`'s own nonce
    (`advance.rs:130-132`, `scheme.rs:155-161`), and `v.nonce` otherwise: a step over one of
    `a`'s nonce accounts moves that account's nonce only (`advance.rs:124-128`), and a step for
    another vector does not touch `a`. -/
theorem advanceEntry_own_nonce {s : SignerStep} {st st' : State} {a : Bytes} {v : VectorAcct}
    (h : advanceEntry C s.message s.slot st s.entry = .ok st') (hv : st.acct a = .vector v) :
    ∃ v', st'.acct a = .vector v' ∧
      v'.nonce = if s.isOwn a then C.hash (s.message ++ v.nonce ++ a ++ s.entry.nextKey)
        else v.nonce := by
  by_cases hva : s.entry.vector = a
  · subst hva
    cases hna : s.entry.nonceAcct with
    | none =>
      obtain ⟨v₀, v', hv₀, -, -, hst'⟩ := advanceEntry_own h hna
      rw [hv] at hv₀
      cases hv₀
      exact ⟨_, hst', by simp [SignerStep.isOwn, hna, digestOf]⟩
    | some na =>
      obtain ⟨v₀, n, v', hv₀, -, -, -, -, -, hst', hnonce, -⟩ := advanceEntry_nonceAcct h hna
      rw [hv] at hv₀
      cases hv₀
      exact ⟨v', hst', by simp [SignerStep.isOwn, hna, hnonce]⟩
  · have hna : s.entry.nonceAcct ≠ some a := by
      intro hna
      obtain ⟨_, n, _, _, hn, _⟩ := advanceEntry_nonceAcct h hna
      rw [hv] at hn
      cases hn
    refine ⟨v, ?_, by simp [SignerStep.isOwn, hva]⟩
    rw [advanceEntry_frame h (fun h' => hva h'.symm) hna]
    exact hv

/-- **Other steps leave `a`'s own nonce alone.** A step that succeeds and is not over `a`'s own
    nonce (a step for another vector, or a step for `a` over one of its nonce accounts,
    `advance.rs:124-128`) leaves at `a` a vector account with the nonce `a` had. -/
theorem advanceEntry_keeps_own_nonce {s : SignerStep} {st st' : State} {a : Bytes}
    {v : VectorAcct} (h : advanceEntry C s.message s.slot st s.entry = .ok st')
    (hv : st.acct a = .vector v) (hs : s.isOwn a = false) :
    ∃ v', st'.acct a = .vector v' ∧ v'.nonce = v.nonce := by
  obtain ⟨v', hv', hn'⟩ := advanceEntry_own_nonce h hv
  exact ⟨v', hv', by simp [hn', hs]⟩

/-- **An own-nonce entry is one step of `Chain.lean`'s recurrence.** If an entry over its
    vector's own nonce succeeds from a state holding at `e.vector` a vector account `v` whose
    nonce is link `i` of a chain at the address `e.vector`, and that chain's message and next key
    number `i` are this entry's message and next key, then the vector account at `e.vector`
    afterwards has the chain's link `i + 1` as its nonce (`scheme.rs:155-161`). -/
theorem advanceEntry_own_chain {m : Bytes} {slot : Nat} {st st' : State} {e : Entry}
    {init : Bytes} {msg key : Nat → Bytes} {i : Nat} {v : VectorAcct}
    (h : advanceEntry C m slot st e = .ok st') (hno : e.nonceAcct = none)
    (hv : st.acct e.vector = .vector v) (hn : v.nonce = nonceAt C.hash init e.vector msg key i)
    (hm : msg i = m) (hk : key i = e.nextKey) :
    ∃ v', st'.acct e.vector = .vector v' ∧
      v'.nonce = nonceAt C.hash init e.vector msg key (i + 1) := by
  obtain ⟨v₀, v', hv₀, -, -, hst⟩ := advanceEntry_own h hno
  rw [hv] at hv₀
  cases hv₀
  refine ⟨_, hst, ?_⟩
  simp only [digestOf, nonceAt_succ, hm, hk, hn]

theorem ownNonceAfter_cons (H : Bytes → Bytes) (a n : Bytes) (s : SignerStep) (r : List SignerStep) :
    ownNonceAfter H a n (s :: r) =
      ownNonceAfter H a (if s.isOwn a then H (s.message ++ n ++ a ++ s.entry.nextKey) else n) r := by
  unfold ownNonceAfter
  rw [ownSteps_cons]
  by_cases hs : s.isOwn a = true
  · rw [ite_eq_left hs, ite_eq_left hs, List.foldl_cons]
  · rw [ite_eq_right hs, ite_eq_right hs]

/-- **`a`'s own nonce along a run.** If a run succeeds from a state holding a vector account `v`
    at `a`, its final state holds a vector account at `a` whose nonce is
    `ownNonceAfter C.hash a v.nonce r`. -/
theorem runSteps_own_nonce {a : Bytes} : ∀ {r : List SignerStep} {st st' : State} {v : VectorAcct},
    runSteps C r st = .ok st' → st.acct a = .vector v →
      ∃ v', st'.acct a = .vector v' ∧ v'.nonce = ownNonceAfter C.hash a v.nonce r
  | [], st, st', v, h, hv => by
    rw [runSteps_nil] at h
    subst h
    exact ⟨v, hv, rfl⟩
  | s :: r, st, st', v, h, hv => by
    obtain ⟨s₁, h₁, h₂⟩ := runSteps_cons.mp h
    obtain ⟨v₁, hv₁, hn₁⟩ := advanceEntry_own_nonce h₁ hv
    obtain ⟨v', hv', hn'⟩ := runSteps_own_nonce h₂ hv₁
    exact ⟨v', hv', by rw [hn', hn₁, ownNonceAfter_cons]⟩

/-- **Folding steps along `Chain.lean`'s recurrence.** Moving `nonceAt k` by the steps `l`, as
    `ownNonceAfter` does, gives `nonceAt (k + l.length)` when `msg` and `key` agree with the
    steps' messages and next keys from index `k` on. -/
theorem foldl_own_chain {H : Bytes → Bytes} {init a : Bytes} {msg key : Nat → Bytes} :
    ∀ (l : List SignerStep) (k : Nat),
      (∀ t (ht : t < l.length), msg (k + t) = l[t].message ∧ key (k + t) = l[t].entry.nextKey) →
      l.foldl (fun n s => H (s.message ++ n ++ a ++ s.entry.nextKey)) (nonceAt H init a msg key k) =
        nonceAt H init a msg key (k + l.length)
  | [], k, _ => by simp
  | s :: l, k, hl => by
    obtain ⟨hm, hk⟩ := hl 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hm hk
    simp only [List.foldl_cons]
    rw [← hm, ← hk, ← nonceAt_succ (H := H) (init := init) (addr := a) (msg := msg) (key := key) k]
    rw [foldl_own_chain l (k + 1) (fun t ht => by
      have := hl (t + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [show k + 1 + t = k + (t + 1) by omega]
      exact this)]
    simp only [List.length_cons]
    congr 1
    omega

/-- `a`'s own nonce after the first `p` steps of `r`, from `H init`, is link number
    `ownCount a r p` of the chain with creation input `init` and the run's own-nonce messages
    and next keys. -/
theorem ownNonceAfter_take (H : Bytes → Bytes) (init a : Bytes) (r : List SignerStep) (p : Nat) :
    ownNonceAfter H a (H init) (r.take p) =
      nonceAt H init a (ownMsg a r) (ownKey a r) (ownCount a r p) := by
  have := foldl_own_chain (H := H) (init := init) (a := a) (msg := ownMsg a r) (key := ownKey a r)
    (ownSteps a (r.take p)) 0 (fun t ht => by rw [Nat.zero_add]; exact ownMsg_of_lt ht)
  rw [Nat.zero_add, nonceAt_zero] at this
  exact this

/-- **At every point of a run, `a`'s own nonce is a link of its chain.** If the run starts from
    a state holding a vector account `v` at `a` whose nonce is `C.hash init`, then the state `s`
    after the run's first `p` steps holds a vector account `w` at `a` with
    `w.nonce = nonceAt C.hash init a (ownMsg a r) (ownKey a r) (ownCount a r p)`: link number
    "how many of the first `p` steps were over `a`'s own nonce", of the chain whose messages and
    next keys are those of `a`'s own-nonce steps of `r`, in order. -/
theorem runSteps_own_nonce_at {init a : Bytes} {r : List SignerStep} {st : State} {v : VectorAcct}
    (hv : st.acct a = .vector v) (hn : v.nonce = C.hash init) {p : Nat} {s : State}
    (hp : runSteps C (r.take p) st = .ok s) :
    ∃ w, s.acct a = .vector w ∧
      w.nonce = nonceAt C.hash init a (ownMsg a r) (ownKey a r) (ownCount a r p) := by
  obtain ⟨w, hw, hwn⟩ := runSteps_own_nonce hp hv
  exact ⟨w, hw, by rw [hwn, hn, ownNonceAfter_take]⟩

/-- **What an own-nonce step hashes.** Under `runSteps_own_nonce_at`'s hypotheses, let the step
    `s` at index `p` of `r` be over `a`'s own nonce, and let the state `t` after the first `p`
    steps hold the vector account `w` at `a`. Then `w.nonce` is the chain's link number
    `ownCount a r p`, and the bytes `s` hashes into its digest, `message ‖ w.nonce ‖ a ‖ next
    key` (`scheme.rs:155`), are the chain's input number `ownCount a r p + 1`. -/
theorem own_input_at {init a : Bytes} {r : List SignerStep} {st : State} {v : VectorAcct}
    (hv : st.acct a = .vector v) (hn : v.nonce = C.hash init) {p : Nat} {s : SignerStep}
    (hp : r[p]? = some s) (hs : s.isOwn a = true) {t : State} {w : VectorAcct}
    (ht : runSteps C (r.take p) st = .ok t) (hw : t.acct a = .vector w) :
    w.nonce = nonceAt C.hash init a (ownMsg a r) (ownKey a r) (ownCount a r p) ∧
      s.message ++ w.nonce ++ a ++ s.entry.nextKey =
        inputAt C.hash init a (ownMsg a r) (ownKey a r) (ownCount a r p + 1) := by
  obtain ⟨w', hw', hwn⟩ := runSteps_own_nonce_at hv hn ht
  rw [hw] at hw'
  cases hw'
  obtain ⟨hmsg, hkey⟩ := ownMsg_at hp hs
  refine ⟨hwn, ?_⟩
  rw [hwn]
  simp only [inputAt, hmsg, hkey, nonceAt]

/-- **Each own-nonce step of a run is one step of the chain.** If a run succeeds from a state
    holding a vector account `v` at `a` with `v.nonce = C.hash init`, then for the step `s` at
    index `p`, if it is over `a`'s own nonce: the state `t` after the first `p` steps holds a
    vector account `w` at `a` whose nonce is the chain's link number `ownCount a r p`; `s` hashed
    exactly the chain's input number `ownCount a r p + 1`; and `C.verify` accepted `s`'s
    signature under `w`'s scheme and key over `signed` of the chain's link number
    `ownCount a r p + 1` (`scheme.rs:155-157`). That link is `a`'s own nonce after the step
    (`runSteps_own_nonce_at` at `p + 1`, with `ownCount_succ_of_own`). -/
theorem runSteps_own_step {init a : Bytes} {r : List SignerStep} {st st' : State} {v : VectorAcct}
    (h : runSteps C r st = .ok st') (hv : st.acct a = .vector v) (hn : v.nonce = C.hash init)
    {p : Nat} {s : SignerStep} (hp : r[p]? = some s) (hs : s.isOwn a = true) :
    ∃ t w, runSteps C (r.take p) st = .ok t ∧ t.acct a = .vector w ∧
      w.nonce = nonceAt C.hash init a (ownMsg a r) (ownKey a r) (ownCount a r p) ∧
      s.message ++ w.nonce ++ a ++ s.entry.nextKey =
        inputAt C.hash init a (ownMsg a r) (ownKey a r) (ownCount a r p + 1) ∧
      C.verify w.scheme w.key
        (signed (nonceAt C.hash init a (ownMsg a r) (ownKey a r) (ownCount a r p + 1)))
        s.entry.sig = true := by
  obtain ⟨t, t', ht, hst⟩ := runSteps_ok_at h hp
  obtain ⟨hva, hno⟩ := SignerStep.isOwn_iff.mp hs
  obtain ⟨w, _, hw, hver, -, -⟩ := advanceEntry_own hst hno
  rw [hva] at hw hver
  obtain ⟨hwn, hin⟩ := own_input_at hv hn hp hs ht hw
  refine ⟨t, w, ht, hw, hwn, hin, ?_⟩
  rw [nonceAt, ← hin]
  exact hver

/-- `Chain.lean`'s `Shape` for `a`'s chain in the run `r`, from the lengths the program fixes:
    SHA-256 outputs 32 bytes; the creation input `seed ‖ slot-hash entry` is 72 bytes
    (`initialize.rs:166`); the address is 32 bytes; every message is 32 bytes, a SHA-256 output
    (`advance.rs:107, 146`). -/
theorem ownShape {init a : Bytes} {r : List SignerStep} (hH : ∀ x, (C.hash x).length = 32)
    (hinit : init.length = 72) (ha : a.length = 32) (hm : ∀ s ∈ r, s.message.length = 32) :
    Shape C.hash init a (ownMsg a r) where
  hash32 := hH
  init72 := hinit
  addr32 := ha
  msg32 i := by
    unfold ownMsg
    cases h : (ownSteps a r)[i]? with
    | none => simp [zero32]
    | some s => simpa using hm s (List.mem_filter.mp (List.mem_of_getElem? h)).1

/-- **Within one life, the vector's own nonce never comes back** (run level). Take a run `r`
    that succeeds from a state holding a vector account `v` at `a` whose nonce is
    `C.hash init`, the program's lengths (`ownShape`), and `NoCollisionOn` over the inputs `a`'s
    own nonce hashed in `r` (`ownInputs`: `init` and the bytes each own-nonce step hashed; since
    `r` succeeds, `mem_ownInputs` shows it holds nothing else). If the states after the first
    `p` and the first `q` steps hold at `a` vector accounts with the same nonce, then as many of
    the first `p` steps as of the first `q` were over `a`'s own nonce. -/
theorem runSteps_own_nonce_never_repeats {init a : Bytes} {r : List SignerStep} {st st' : State}
    {v : VectorAcct} (hH : ∀ x, (C.hash x).length = 32) (hinit : init.length = 72)
    (ha : a.length = 32) (hm : ∀ s ∈ r, s.message.length = 32)
    (_h : runSteps C r st = .ok st') (hv : st.acct a = .vector v) (hn : v.nonce = C.hash init)
    (hnc : NoCollisionOn C.hash (ownInputs C.hash init a r))
    {p q : Nat} {sp sq : State} (hp : runSteps C (r.take p) st = .ok sp)
    (hq : runSteps C (r.take q) st = .ok sq) {wp wq : VectorAcct}
    (hwp : sp.acct a = .vector wp) (hwq : sq.acct a = .vector wq) (heq : wp.nonce = wq.nonce) :
    ownCount a r p = ownCount a r q := by
  obtain ⟨wp', hwp', hp'⟩ := runSteps_own_nonce_at hv hn hp
  obtain ⟨wq', hwq', hq'⟩ := runSteps_own_nonce_at hv hn hq
  rw [hwp] at hwp'
  cases hwp'
  rw [hwq] at hwq'
  cases hwq'
  exact nonceAt_inj (ownShape hH hinit ha hm) hnc (ownCount_le a r p) (ownCount_le a r q)
    (hp'.symm.trans (heq.trans hq'))

/-- **Once moved, the own nonce never returns** (`runSteps_own_nonce_never_repeats`, restated).
    Under the same hypotheses (the run `r` succeeds), if a step at index `i` with `p ≤ i < q` is
    over `a`'s own nonce, then `a`'s own nonce after the first `p` steps differs from its own
    nonce after the first `q`. -/
theorem runSteps_own_nonce_moves {init a : Bytes} {r : List SignerStep} {st st' : State}
    {v : VectorAcct} (hH : ∀ x, (C.hash x).length = 32) (hinit : init.length = 72)
    (ha : a.length = 32) (hm : ∀ s ∈ r, s.message.length = 32)
    (h : runSteps C r st = .ok st') (hv : st.acct a = .vector v) (hn : v.nonce = C.hash init)
    (hnc : NoCollisionOn C.hash (ownInputs C.hash init a r))
    {p i q : Nat} (hpi : p ≤ i) (hiq : i < q) {s : SignerStep} (hi : r[i]? = some s)
    (hs : s.isOwn a = true) {sp sq : State} (hp : runSteps C (r.take p) st = .ok sp)
    (hq : runSteps C (r.take q) st = .ok sq) {wp wq : VectorAcct}
    (hwp : sp.acct a = .vector wp) (hwq : sq.acct a = .vector wq) : wp.nonce ≠ wq.nonce := by
  intro heq
  have h₀ := runSteps_own_nonce_never_repeats hH hinit ha hm h hv hn hnc hp hq hwp hwq heq
  have h₁ := ownCount_mono a r hpi
  have h₂ := ownCount_succ_of_own hi hs
  have h₃ := ownCount_mono a r (show i + 1 ≤ q by omega)
  omega

/-- **No own-nonce authorization lands twice** (run level). Under the hypotheses of
    `runSteps_own_nonce_never_repeats` (the run `r` succeeds), take two steps `s₁`, `s₂` of `r`
    at indices `p < q`,
    both over `a`'s own nonce, and the states `t₁`, `t₂` before them, holding the vector
    accounts `w₁`, `w₂` at `a`. The bytes the two steps verify a signature over,
    `signed (SHA256(message ‖ own nonce ‖ a ‖ next key))` with each one's own message, nonce and
    next key (`scheme.rs:155-157`; `runSteps_own_step`), differ. -/
theorem runSteps_own_no_replay {init a : Bytes} {r : List SignerStep} {st st' : State}
    {v : VectorAcct} (hH : ∀ x, (C.hash x).length = 32) (hinit : init.length = 72)
    (ha : a.length = 32) (hm : ∀ s ∈ r, s.message.length = 32)
    (_h : runSteps C r st = .ok st') (hv : st.acct a = .vector v) (hn : v.nonce = C.hash init)
    (hnc : NoCollisionOn C.hash (ownInputs C.hash init a r))
    {p q : Nat} (hpq : p < q) {s₁ s₂ : SignerStep} (h₁ : r[p]? = some s₁) (h₂ : r[q]? = some s₂)
    (ho₁ : s₁.isOwn a = true) (ho₂ : s₂.isOwn a = true) {t₁ t₂ : State} {w₁ w₂ : VectorAcct}
    (ht₁ : runSteps C (r.take p) st = .ok t₁) (hw₁ : t₁.acct a = .vector w₁)
    (ht₂ : runSteps C (r.take q) st = .ok t₂) (hw₂ : t₂.acct a = .vector w₂) :
    signed (digestOf C s₁.message w₁.nonce a s₁.entry.nextKey) ≠
      signed (digestOf C s₂.message w₂.nonce a s₂.entry.nextKey) := by
  intro heq
  have hd := signed_injective heq
  obtain ⟨-, hin₁⟩ := own_input_at hv hn h₁ ho₁ ht₁ hw₁
  obtain ⟨-, hin₂⟩ := own_input_at hv hn h₂ ho₂ ht₂ hw₂
  have hc₁ := ownCount_succ_of_own h₁ ho₁
  have hc₂ := ownCount_mono a r (show p + 1 ≤ q by omega)
  have hc₃ := ownCount_succ_of_own h₂ ho₂
  have hle := ownCount_le a r (q + 1)
  simp only [digestOf] at hd
  rw [hin₁, hin₂] at hd
  exact nonce_never_repeats (ownShape hH hinit ha hm) hnc (ownCount a r p + 1)
    (ownCount a r q + 1) (by omega) (by omega) hd

/-- Each element of a filtered list sits at some index of the list, after as many elements
    passing the filter as its own index in the filtered list. -/
theorem filter_index {α : Type} (P : α → Bool) : ∀ (l : List α) (j : Nat),
    j < (l.filter P).length → ∃ p, l[p]? = (l.filter P)[j]? ∧ ((l.take p).filter P).length = j
  | [], j, hj => by simp at hj
  | x :: l, j, hj => by
    by_cases hx : P x = true
    · have hf : (x :: l).filter P = x :: l.filter P := List.filter_cons_of_pos hx
      cases j with
      | zero => exact ⟨0, by rw [hf]; rfl, by simp⟩
      | succ j =>
        have hj' : j < (l.filter P).length := by rw [hf] at hj; simp at hj; omega
        obtain ⟨p, hp, hc⟩ := filter_index P l j hj'
        refine ⟨p + 1, ?_, ?_⟩
        · rw [List.getElem?_cons_succ, hp, hf, List.getElem?_cons_succ]
        · rw [List.take_succ_cons, List.filter_cons_of_pos hx, List.length_cons, hc]
    · have hf : (x :: l).filter P = l.filter P := List.filter_cons_of_neg hx
      have hj' : j < (l.filter P).length := by rw [hf] at hj; exact hj
      obtain ⟨p, hp, hc⟩ := filter_index P l j hj'
      refine ⟨p + 1, ?_, ?_⟩
      · rw [List.getElem?_cons_succ, hp, hf]
      · rw [List.take_succ_cons, List.filter_cons_of_neg hx, hc]

/-- **`ownInputs` holds only inputs the run hashed.** If a run `r` succeeds from a state holding a
    vector account `v` at `a` with `v.nonce = C.hash init`, every element of
    `ownInputs C.hash init a r` is `init`, or is the bytes `message ‖ own nonce ‖ a ‖ next key`
    that some step of `r` over `a`'s own nonce hashed (`scheme.rs:155`), with the own nonce `a`
    held in the state before that step. -/
theorem mem_ownInputs {init a : Bytes} {r : List SignerStep} {st st' : State} {v : VectorAcct}
    (h : runSteps C r st = .ok st') (hv : st.acct a = .vector v) (hn : v.nonce = C.hash init)
    {x : Bytes} (hx : x ∈ ownInputs C.hash init a r) :
    x = init ∨ ∃ p s t w, r[p]? = some s ∧ s.isOwn a = true ∧
      runSteps C (r.take p) st = .ok t ∧ t.acct a = .vector w ∧
      x = s.message ++ w.nonce ++ a ++ s.entry.nextKey := by
  unfold ownInputs runInputs at hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at hi
  cases i with
  | zero => exact .inl rfl
  | succ j =>
    right
    have hj : j < (ownSteps a r).length := by omega
    obtain ⟨p, hp, hc⟩ := filter_index (SignerStep.isOwn a) r j hj
    obtain ⟨s, hs⟩ : ∃ s, (ownSteps a r)[j]? = some s := ⟨_, List.getElem?_eq_getElem hj⟩
    have hrp : r[p]? = some s := hp.trans hs
    have hown : s.isOwn a = true := (List.mem_filter.mp (List.mem_of_getElem? hs)).2
    obtain ⟨t, ht⟩ := runSteps_take h p
    obtain ⟨w, hw, -⟩ := runSteps_own_nonce_at hv hn ht
    obtain ⟨-, hin⟩ := own_input_at hv hn hrp hown ht hw
    refine ⟨p, s, t, w, hrp, hown, ht, hw, ?_⟩
    rw [hin]
    have hcount : ownCount a r p = j := hc
    rw [hcount]

end Own

/-! ### One `Advance`, and a sequence of them -/

/-- The entries of `es` over `a`'s own nonce, in order: those for `a` with no nonce account
    (`advance.rs:130-132`). -/
def ownEntries (a : Bytes) (es : List Entry) : List Entry :=
  es.filter fun e => decide (e.vector = a) && e.nonceAcct.isNone

section AdvanceLevel

variable {C : Crypto}

theorem ownSteps_advanceSteps (a : Bytes) (slot : Nat) (m : Bytes) (es : List Entry) :
    ownSteps a (advanceSteps slot m es) = advanceSteps slot m (ownEntries a es) := by
  unfold ownSteps advanceSteps ownEntries
  rw [List.filter_map]
  rfl

/-- **One `Advance` moves `a` along its chain, one link per own-nonce entry, all with the
    `Advance`'s message.** If an `Advance` with message `m` succeeds from a state holding a
    vector account `v` at `a`, and `v.nonce` is link `k` of a chain (`nonceAt … k`) whose
    messages from index `k` on are `m`, as many times as the `Advance` has entries over `a`'s own
    nonce (`ownEntries a es`), and whose next keys from index `k` on are those entries' next
    keys in order, then the final state holds a vector account at `a` whose nonce is link
    `k + (ownEntries a es).length` of that chain. An account listed several times takes that
    many consecutive steps with the same message (`advance.rs:39-40`); entries over its nonce
    accounts, and entries for other accounts, are not steps of this chain. -/
theorem advance_follows_chain {slot vu : Nat} {m : Bytes} {es : List Entry} {st st' : State}
    {a : Bytes} {v : VectorAcct} (h : advance C slot vu m es st = .ok st')
    (hv : st.acct a = .vector v) {init : Bytes} {msg key : Nat → Bytes} {k : Nat}
    (hn : v.nonce = nonceAt C.hash init a msg key k)
    (hmsg : ∀ t < (ownEntries a es).length, msg (k + t) = m)
    (hkey : ∀ t (ht : t < (ownEntries a es).length), key (k + t) = (ownEntries a es)[t].nextKey) :
    ∃ v', st'.acct a = .vector v' ∧
      v'.nonce = nonceAt C.hash init a msg key (k + (ownEntries a es).length) := by
  obtain ⟨v', hv', hn'⟩ := runSteps_own_nonce (advance_runSteps h) hv
  refine ⟨v', hv', ?_⟩
  rw [hn', ownNonceAfter, ownSteps_advanceSteps, hn]
  have := foldl_own_chain (H := C.hash) (init := init) (a := a) (msg := msg) (key := key)
    (advanceSteps slot m (ownEntries a es)) k (fun t ht => by
      simp only [advanceSteps, List.length_map] at ht
      simp only [advanceSteps, List.getElem_map]
      exact ⟨hmsg t ht, hkey t ht⟩)
  rw [this]
  simp [advanceSteps]

theorem callSteps_take_drop (cs : List AdvanceCall) (k : Nat) :
    callSteps cs = callSteps (cs.take k) ++ callSteps (cs.drop k) := by
  unfold callSteps
  rw [← List.flatMap_append, List.take_append_drop]

theorem callSteps_take_length (cs : List AdvanceCall) (k : Nat) :
    (callSteps cs).take (callSteps (cs.take k)).length = callSteps (cs.take k) := by
  rw [callSteps_take_drop cs k, List.take_left]

/-- The messages of a sequence of `Advance`s' signer steps are the `Advance`s' own messages. -/
theorem message_mem_callSteps {cs : List AdvanceCall} {s : SignerStep} (hs : s ∈ callSteps cs) :
    ∃ c ∈ cs, s.message = c.message := by
  obtain ⟨c, hc, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hs
  exact ⟨c, hc, rfl⟩

/-- `a`'s own-nonce steps in a sequence of `Advance`s: each `Advance`'s own-nonce entries for
    `a`, in order, each with that `Advance`'s message and slot. -/
theorem ownSteps_callSteps (a : Bytes) : ∀ cs : List AdvanceCall,
    ownSteps a (callSteps cs) = cs.flatMap fun c => advanceSteps c.slot c.message (ownEntries a c.entries)
  | [] => rfl
  | c :: cs => by
    have ih := ownSteps_callSteps a cs
    simp only [callSteps, List.flatMap_cons, ownSteps_append, ownSteps_advanceSteps] at ih ⊢
    rw [ih]

/-- The state after the first `k` `Advance`s of a sequence is the state after the corresponding
    prefix of its signer steps. -/
theorem runAdvances_take {cs : List AdvanceCall} {st s : State} {k : Nat}
    (h : runAdvances C (cs.take k) st = .ok s) :
    runSteps C ((callSteps cs).take (callSteps (cs.take k)).length) st = .ok s := by
  rw [callSteps_take_length]
  exact runAdvances_runSteps h

/-- **A sequence of `Advance`s moves `a` along one chain.** If a sequence of `Advance`s, each with
    its own slot and message, succeeds from a state holding a vector account `v` at `a` with
    `v.nonce = C.hash init`, then the state after the first `k` of them holds a vector account
    at `a` whose nonce is link `(ownSteps a (callSteps (cs.take k))).length` (the number of
    own-nonce entries for `a` in those `k` `Advance`s) of the chain whose messages and next keys
    are those of `a`'s own-nonce entries in the whole sequence, each with its `Advance`'s message
    (`ownSteps_callSteps`). For `k = cs.length` this is the final state. -/
theorem runAdvances_own_nonce_at {cs : List AdvanceCall} {st s : State} {a init : Bytes}
    {v : VectorAcct} (hv : st.acct a = .vector v) (hn : v.nonce = C.hash init) {k : Nat}
    (h : runAdvances C (cs.take k) st = .ok s) :
    ∃ w, s.acct a = .vector w ∧
      w.nonce = nonceAt C.hash init a (ownMsg a (callSteps cs)) (ownKey a (callSteps cs))
        (ownSteps a (callSteps (cs.take k))).length := by
  obtain ⟨w, hw, hwn⟩ := runSteps_own_nonce_at (r := callSteps cs) hv hn (runAdvances_take h)
  refine ⟨w, hw, ?_⟩
  rw [hwn]
  unfold ownCount
  rw [callSteps_take_length]

/-- **Across a sequence of `Advance`s, `a`'s own nonce never comes back.** If a sequence of
    `Advance`s with 32-byte messages succeeds from a state holding a vector account `v` at `a`
    with `v.nonce = C.hash init`, with `C.hash`'s 32-byte outputs, a 72-byte `init`, a 32-byte `a`
    and `NoCollisionOn` over the inputs `a`'s own nonce hashed along the sequence
    (`ownInputs`; the sequence succeeds, so by `mem_ownInputs` it holds nothing else), and `a`
    holds the same own nonce after the first `k₁` and after the first `k₂` `Advance`s, then those
    two prefixes have as many own-nonce entries for `a`: none of the `Advance`s between them has
    one. -/
theorem runAdvances_own_nonce_never_repeats {cs : List AdvanceCall} {st st' : State}
    {a init : Bytes}
    {v : VectorAcct} (hH : ∀ x, (C.hash x).length = 32) (hinit : init.length = 72)
    (ha : a.length = 32) (hm : ∀ c ∈ cs, c.message.length = 32)
    (h : runAdvances C cs st = .ok st') (hv : st.acct a = .vector v) (hn : v.nonce = C.hash init)
    (hnc : NoCollisionOn C.hash (ownInputs C.hash init a (callSteps cs)))
    {k₁ k₂ : Nat} {s₁ s₂ : State} (h₁ : runAdvances C (cs.take k₁) st = .ok s₁)
    (h₂ : runAdvances C (cs.take k₂) st = .ok s₂) {w₁ w₂ : VectorAcct}
    (hw₁ : s₁.acct a = .vector w₁) (hw₂ : s₂.acct a = .vector w₂) (heq : w₁.nonce = w₂.nonce) :
    (ownSteps a (callSteps (cs.take k₁))).length = (ownSteps a (callSteps (cs.take k₂))).length := by
  have hm' : ∀ s ∈ callSteps cs, s.message.length = 32 := by
    intro s hs
    obtain ⟨c, hc, he⟩ := message_mem_callSteps hs
    rw [he]
    exact hm c hc
  have := runSteps_own_nonce_never_repeats hH hinit ha hm' (runAdvances_runSteps h) hv hn hnc
    (runAdvances_take h₁)
    (runAdvances_take h₂) hw₁ hw₂ heq
  unfold ownCount at this
  rwa [callSteps_take_length, callSteps_take_length] at this

/-- **A sequence of committed transactions moves `a` along one chain.** If a sequence of
    transactions, each with its own slot and message, all commit from a state holding a vector
    account `v` at `a` with `v.nonce = C.hash init`, the final state holds a vector account at
    `a` whose nonce is link `(ownSteps a (txsSteps ts)).length` of the chain of `a`'s own-nonce
    steps in those transactions (`execTx_runSteps`). The run-level theorems above apply to
    `txsSteps ts` as they stand. -/
theorem runTxs_own_nonce {ts : List TxCall} {st st' : State} {a init : Bytes} {v : VectorAcct}
    (h : runTxs C ts st = .ok st') (hv : st.acct a = .vector v) (hn : v.nonce = C.hash init) :
    ∃ w, st'.acct a = .vector w ∧
      w.nonce = nonceAt C.hash init a (ownMsg a (txsSteps ts)) (ownKey a (txsSteps ts))
        (ownSteps a (txsSteps ts)).length := by
  have hr := runTxs_runSteps h
  rw [← List.take_length (l := txsSteps ts)] at hr
  obtain ⟨w, hw, hwn⟩ := runSteps_own_nonce_at hv hn hr
  refine ⟨w, hw, ?_⟩
  rw [hwn]
  unfold ownCount
  rw [List.take_length]

end AdvanceLevel

/-! ## A nonce account's nonce along a run -/

/-- Whether `s` is over the nonce account `na`: its entry lists `na` right after its vector
    (`advance.rs:112-120`). -/
def SignerStep.isOver (na : Bytes) (s : SignerStep) : Bool :=
  decide (s.entry.nonceAcct = some na)

theorem SignerStep.isOver_iff {na : Bytes} {s : SignerStep} :
    s.isOver na = true ↔ s.entry.nonceAcct = some na := by
  simp [SignerStep.isOver]

/-- Each step of `r`, paired with the vector `a`'s own nonce just before it, as a successful run
    from own nonce `n` moves it (`withOwnNonce_getElem?`, `runSteps_own_nonce`). -/
def withOwnNonce (H : Bytes → Bytes) (a : Bytes) : Bytes → List SignerStep → List (SignerStep × Bytes)
  | _, [] => []
  | n, s :: r =>
    (s, n) :: withOwnNonce H a (if s.isOwn a then H (s.message ++ n ++ a ++ s.entry.nextKey) else n) r

/-- The steps of `r` over the nonce account `na` of the vector `vaddr`, in order, each with
    `vaddr`'s own nonce just before it, `vaddr`'s own nonce starting the run as `vn`. -/
def naSteps (H : Bytes → Bytes) (na vaddr vn : Bytes) (r : List SignerStep) :
    List (SignerStep × Bytes) :=
  (withOwnNonce H vaddr vn r).filter fun x => x.1.isOver na

/-- How many of the first `p` steps of `r` are over the nonce account `na`. -/
def naCount (na : Bytes) (r : List SignerStep) (p : Nat) : Nat :=
  ((r.take p).filter (SignerStep.isOver na)).length

/-- The nonce account `na`'s nonce after the steps `r`, from `N`, its vector `vaddr`'s own nonce
    starting at `vn`: each step over `na` installs
    `SHA256(message ‖ SHA256(nonce ‖ vector's own nonce) ‖ vaddr ‖ next key)`
    (`advance.rs:124-128`, `state.rs:218-221`, `scheme.rs:155-161`), and no other step moves it
    (`runSteps_na_nonce`). -/
def naNonceAfter (H : Bytes → Bytes) (na vaddr vn N : Bytes) (r : List SignerStep) : Bytes :=
  (naSteps H na vaddr vn r).foldl
    (fun N x => H (x.1.message ++ H (N ++ x.2) ++ vaddr ++ x.1.entry.nextKey)) N

/-- The message of the nonce account `na`'s step number `i` in `r`. Past the last one it is
    `zero32`, which, as for `ownMsg`, no conclusion depends on; it keeps `NaShape`'s
    message-length field true at every index (`naShape`). -/
def naMsg (H : Bytes → Bytes) (na vaddr vn : Bytes) (r : List SignerStep) (i : Nat) : Bytes :=
  ((naSteps H na vaddr vn r)[i]?.map fun x => x.1.message).getD zero32

/-- The next key of `na`'s step number `i` in `r` (empty past the last). -/
def naKey (H : Bytes → Bytes) (na vaddr vn : Bytes) (r : List SignerStep) (i : Nat) : Bytes :=
  ((naSteps H na vaddr vn r)[i]?.map fun x => x.1.entry.nextKey).getD []

/-- The vector's own nonce at `na`'s step number `i` in `r` (empty past the last). -/
def naVn (H : Bytes → Bytes) (na vaddr vn : Bytes) (r : List SignerStep) (i : Nat) : Bytes :=
  ((naSteps H na vaddr vn r)[i]?.map Prod.snd).getD []

/-- The inputs of the nonce account `na`'s chain in the run `r`: its creation input `init`, and
    for each of `r`'s steps over `na` the outer and the inner input it hashes
    (`mem_naInputs`, `na_input_at`). -/
def naInputs (H : Bytes → Bytes) (init na vaddr vn : Bytes) (r : List SignerStep) : List Bytes :=
  naRunInputs H init vaddr (naMsg H na vaddr vn r) (naKey H na vaddr vn r) (naVn H na vaddr vn r)
    (naSteps H na vaddr vn r).length

section Na

variable {C : Crypto}

theorem withOwnNonce_take (H : Bytes → Bytes) (a : Bytes) : ∀ (n : Bytes) (r : List SignerStep)
    (p : Nat), withOwnNonce H a n (r.take p) = (withOwnNonce H a n r).take p
  | n, [], p => by simp [withOwnNonce]
  | n, s :: r, 0 => by simp [withOwnNonce]
  | n, s :: r, p + 1 => by
    simp only [List.take_succ_cons, withOwnNonce]
    rw [withOwnNonce_take]

theorem withOwnNonce_map_fst (H : Bytes → Bytes) (a : Bytes) : ∀ (n : Bytes) (r : List SignerStep),
    (withOwnNonce H a n r).map Prod.fst = r
  | n, [] => rfl
  | n, s :: r => by
    simp only [withOwnNonce, List.map_cons]
    rw [withOwnNonce_map_fst]

/-- Step `p` of `withOwnNonce` is step `p` of the run with `a`'s own nonce after the first `p`
    steps. -/
theorem withOwnNonce_getElem? (H : Bytes → Bytes) (a : Bytes) : ∀ (n : Bytes)
    (r : List SignerStep) (p : Nat),
    (withOwnNonce H a n r)[p]? = r[p]?.map fun s => (s, ownNonceAfter H a n (r.take p))
  | n, [], p => by simp [withOwnNonce]
  | n, s :: r, 0 => by simp [withOwnNonce, ownNonceAfter, ownSteps]
  | n, s :: r, p + 1 => by
    simp only [withOwnNonce, List.getElem?_cons_succ, List.take_succ_cons]
    rw [withOwnNonce_getElem?, ownNonceAfter_cons]

theorem length_naSteps (H : Bytes → Bytes) (na vaddr vn : Bytes) (r : List SignerStep) :
    (naSteps H na vaddr vn r).length = (r.filter (SignerStep.isOver na)).length := by
  unfold naSteps
  have h := congrArg (fun l => (l.filter (SignerStep.isOver na)).length)
    (withOwnNonce_map_fst H vaddr vn r)
  rw [← h, List.filter_map, List.length_map]
  rfl

theorem naCount_eq (H : Bytes → Bytes) (na vaddr vn : Bytes) (r : List SignerStep) (p : Nat) :
    naCount na r p = (naSteps H na vaddr vn (r.take p)).length :=
  (length_naSteps H na vaddr vn (r.take p)).symm

theorem naSteps_take_drop (H : Bytes → Bytes) (na vaddr vn : Bytes) (r : List SignerStep) (p : Nat) :
    naSteps H na vaddr vn r = naSteps H na vaddr vn (r.take p) ++
      ((withOwnNonce H vaddr vn r).drop p).filter fun x => x.1.isOver na := by
  unfold naSteps
  rw [withOwnNonce_take, ← List.filter_append, List.take_append_drop]

theorem naCount_le (na : Bytes) (r : List SignerStep) (p : Nat) :
    naCount na r p ≤ (r.filter (SignerStep.isOver na)).length := by
  unfold naCount
  have h := congrArg (fun l => (l.filter (SignerStep.isOver na)).length) (List.take_append_drop p r)
  simp only [List.filter_append, List.length_append] at h
  omega

theorem naCount_mono (na : Bytes) (r : List SignerStep) {p q : Nat} (h : p ≤ q) :
    naCount na r p ≤ naCount na r q := by
  unfold naCount
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.filter_append, List.length_append]
  omega

theorem naCount_succ_of_over {na : Bytes} {r : List SignerStep} {i : Nat} {s : SignerStep}
    (hi : r[i]? = some s) (hs : s.isOver na = true) : naCount na r (i + 1) = naCount na r i + 1 := by
  unfold naCount
  rw [List.take_add_one, hi, List.filter_append]
  simp [hs]

/-- The step at index `p` of `r`, when it is over `na`, is `na`'s step number `naCount na r p`,
    paired with its vector's own nonce after the first `p` steps. -/
theorem naSteps_at (H : Bytes → Bytes) {na vaddr vn : Bytes} {r : List SignerStep} {p : Nat}
    {s : SignerStep} (hp : r[p]? = some s) (hs : s.isOver na = true) :
    (naSteps H na vaddr vn r)[naCount na r p]? = some (s, ownNonceAfter H vaddr vn (r.take p)) := by
  have hW : (withOwnNonce H vaddr vn r)[p]? = some (s, ownNonceAfter H vaddr vn (r.take p)) := by
    rw [withOwnNonce_getElem?, hp]
    rfl
  obtain ⟨hlen, hWp⟩ := List.getElem?_eq_some_iff.mp hW
  rw [naSteps_take_drop H na vaddr vn r p, List.drop_eq_getElem_cons hlen, hWp,
    List.filter_cons_of_pos (by simpa using hs), naCount_eq H na vaddr vn r p,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem naMsg_of_lt (H : Bytes → Bytes) {na vaddr vn : Bytes} {r : List SignerStep} {p t : Nat}
    (ht : t < (naSteps H na vaddr vn (r.take p)).length) :
    naMsg H na vaddr vn r t = (naSteps H na vaddr vn (r.take p))[t].1.message ∧
      naKey H na vaddr vn r t = (naSteps H na vaddr vn (r.take p))[t].1.entry.nextKey ∧
      naVn H na vaddr vn r t = (naSteps H na vaddr vn (r.take p))[t].2 := by
  have h : (naSteps H na vaddr vn r)[t]? = some (naSteps H na vaddr vn (r.take p))[t] := by
    rw [naSteps_take_drop H na vaddr vn r p, List.getElem?_append_left ht,
      List.getElem?_eq_getElem ht]
  simp [naMsg, naKey, naVn, h]

theorem naMsg_at (H : Bytes → Bytes) {na vaddr vn : Bytes} {r : List SignerStep} {p : Nat}
    {s : SignerStep} (hp : r[p]? = some s) (hs : s.isOver na = true) :
    naMsg H na vaddr vn r (naCount na r p) = s.message ∧
      naKey H na vaddr vn r (naCount na r p) = s.entry.nextKey ∧
      naVn H na vaddr vn r (naCount na r p) = ownNonceAfter H vaddr vn (r.take p) := by
  have h := naSteps_at H (vaddr := vaddr) (vn := vn) hp hs
  simp [naMsg, naKey, naVn, h]

/-- **One step and a nonce account.** A step that succeeds from a state holding a nonce account
    `n` at `na`, whose vector `n.vector` holds the vector account `v`, leaves a nonce account
    `n'` at `na` of the same vector, whose nonce is
    `SHA256(message ‖ SHA256(n.nonce ‖ v.nonce) ‖ n.vector ‖ next key)` if the step is over `na`
    (`advance.rs:124-128`, `state.rs:218-221`, `scheme.rs:155-161`) and `n.nonce` otherwise. -/
theorem advanceEntry_na_nonce {s : SignerStep} {st st' : State} {na : Bytes} {n : NonceAcct}
    {v : VectorAcct} (h : advanceEntry C s.message s.slot st s.entry = .ok st')
    (hn : st.acct na = .nonce n) (hv : st.acct n.vector = .vector v) :
    ∃ n', st'.acct na = .nonce n' ∧ n'.vector = n.vector ∧
      n'.nonce = if s.isOver na then
          C.hash (s.message ++ C.hash (n.nonce ++ v.nonce) ++ n.vector ++ s.entry.nextKey)
        else n.nonce := by
  by_cases hov : s.entry.nonceAcct = some na
  · obtain ⟨v₀, n₀, v', hv₀, hn₀, hvec, -, -, hst', -, -⟩ := advanceEntry_nonceAcct h hov
    rw [hn] at hn₀
    cases hn₀
    rw [← hvec, hv] at hv₀
    cases hv₀
    refine ⟨_, hst', rfl, ?_⟩
    simp [SignerStep.isOver, hov, digestOf, signedNonce, hvec]
  · have hne : na ≠ s.entry.vector := by
      intro he
      obtain ⟨v₀, hv₀⟩ := advanceEntry_reads_vector h
      rw [← he, hn] at hv₀
      cases hv₀
    refine ⟨n, ?_, rfl, by simp [SignerStep.isOver, hov]⟩
    rw [advanceEntry_frame h hne (fun h' => hov h')]
    exact hn

/-- **An entry over a nonce account is one step of `Chain.lean`'s nonce-account recurrence.**
    If an entry over the nonce account `na` succeeds from a state holding at `na` a nonce account
    `n` whose nonce is link `i` of a nonce-account chain of the vector `n.vector`, which holds the
    vector account `v`, and that chain's message, next key and vector nonce number `i` are this
    entry's message, its next key and `v.nonce`, then afterwards `na` holds a nonce account of
    the same vector whose nonce is the chain's link `i + 1` (`advance.rs:125-128`,
    `state.rs:218-221`, `scheme.rs:155-161`). -/
theorem advanceEntry_na_chain {m : Bytes} {slot : Nat} {st st' : State} {e : Entry} {na : Bytes}
    {init : Bytes} {msg key vn : Nat → Bytes} {i : Nat} {n : NonceAcct} {v : VectorAcct}
    (h : advanceEntry C m slot st e = .ok st') (hna : e.nonceAcct = some na)
    (hn : st.acct na = .nonce n) (hv : st.acct n.vector = .vector v)
    (hN : n.nonce = naNonceAt C.hash init n.vector msg key vn i)
    (hm : msg i = m) (hk : key i = e.nextKey) (hvn : vn i = v.nonce) :
    ∃ n', st'.acct na = .nonce n' ∧ n'.vector = n.vector ∧
      n'.nonce = naNonceAt C.hash init n.vector msg key vn (i + 1) := by
  obtain ⟨v₀, n₀, _, hv₀, hn₀, hvec, -, -, hst', -, -⟩ := advanceEntry_nonceAcct h hna
  rw [hn] at hn₀
  cases hn₀
  rw [← hvec, hv] at hv₀
  cases hv₀
  refine ⟨_, hst', rfl, ?_⟩
  simp only [digestOf, signedNonce, naNonceAt_succ, hm, hk, hvn, hN, hvec]

theorem naNonceAfter_cons (H : Bytes → Bytes) (na vaddr vn N : Bytes) (s : SignerStep)
    (r : List SignerStep) :
    naNonceAfter H na vaddr vn N (s :: r) =
      naNonceAfter H na vaddr
        (if s.isOwn vaddr then H (s.message ++ vn ++ vaddr ++ s.entry.nextKey) else vn)
        (if s.isOver na then H (s.message ++ H (N ++ vn) ++ vaddr ++ s.entry.nextKey) else N) r := by
  unfold naNonceAfter naSteps
  simp only [withOwnNonce]
  by_cases hs : s.isOver na = true
  · rw [List.filter_cons_of_pos (by simpa using hs), List.foldl_cons, ite_eq_left hs]
  · rw [List.filter_cons_of_neg (by simpa using hs), ite_eq_right hs]

/-- **A nonce account's nonce along a run.** If a run succeeds from a state holding a nonce
    account `n` at `na` whose vector `n.vector` holds the vector account `v`, the final state
    holds a nonce account `n'` at `na` of the same vector with
    `n'.nonce = naNonceAfter C.hash na n.vector v.nonce n.nonce r`. -/
theorem runSteps_na_nonce {na : Bytes} : ∀ {r : List SignerStep} {st st' : State} {n : NonceAcct}
    {v : VectorAcct}, runSteps C r st = .ok st' → st.acct na = .nonce n →
      st.acct n.vector = .vector v →
      ∃ n', st'.acct na = .nonce n' ∧ n'.vector = n.vector ∧
        n'.nonce = naNonceAfter C.hash na n.vector v.nonce n.nonce r
  | [], st, st', n, v, h, hn, _ => by
    rw [runSteps_nil] at h
    subst h
    exact ⟨n, hn, rfl, rfl⟩
  | s :: r, st, st', n, v, h, hn, hv => by
    obtain ⟨s₁, h₁, h₂⟩ := runSteps_cons.mp h
    obtain ⟨n₁, hn₁, hvec₁, hnn₁⟩ := advanceEntry_na_nonce h₁ hn hv
    obtain ⟨v₁, hv₁, hvn₁⟩ := advanceEntry_own_nonce h₁ hv
    have hv₁' : s₁.acct n₁.vector = .vector v₁ := by rw [hvec₁]; exact hv₁
    obtain ⟨n', hn', hvec', hnn'⟩ := runSteps_na_nonce h₂ hn₁ hv₁'
    refine ⟨n', hn', hvec'.trans hvec₁, ?_⟩
    rw [hnn', naNonceAfter_cons, hvec₁, hnn₁, hvn₁]

/-- **Folding steps along `Chain.lean`'s nonce-account recurrence.** -/
theorem foldl_na_chain {H : Bytes → Bytes} {init vaddr : Bytes} {msg key vn : Nat → Bytes} :
    ∀ (l : List (SignerStep × Bytes)) (k : Nat),
      (∀ t (ht : t < l.length), msg (k + t) = l[t].1.message ∧
        key (k + t) = l[t].1.entry.nextKey ∧ vn (k + t) = l[t].2) →
      l.foldl (fun N x => H (x.1.message ++ H (N ++ x.2) ++ vaddr ++ x.1.entry.nextKey))
          (naNonceAt H init vaddr msg key vn k) =
        naNonceAt H init vaddr msg key vn (k + l.length)
  | [], k, _ => by simp
  | x :: l, k, hl => by
    obtain ⟨hm, hk, hw⟩ := hl 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hm hk hw
    simp only [List.foldl_cons]
    rw [← hm, ← hk, ← hw,
      ← naNonceAt_succ (H := H) (init := init) (vaddr := vaddr) (msg := msg) (key := key) (vn := vn) k]
    rw [foldl_na_chain l (k + 1) (fun t ht => by
      have := hl (t + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [show k + 1 + t = k + (t + 1) by omega]
      exact this)]
    simp only [List.length_cons]
    congr 1
    omega

/-- The nonce account's nonce after the first `p` steps of `r`, from `H init`, is link number
    `naCount na r p` of the nonce-account chain with creation input `init` and the run's
    messages, next keys and vector nonces at its steps over `na`. -/
theorem naNonceAfter_take (H : Bytes → Bytes) (init na vaddr vn : Bytes) (r : List SignerStep)
    (p : Nat) :
    naNonceAfter H na vaddr vn (H init) (r.take p) =
      naNonceAt H init vaddr (naMsg H na vaddr vn r) (naKey H na vaddr vn r)
        (naVn H na vaddr vn r) (naCount na r p) := by
  have := foldl_na_chain (H := H) (init := init) (vaddr := vaddr) (msg := naMsg H na vaddr vn r)
    (key := naKey H na vaddr vn r) (vn := naVn H na vaddr vn r) (naSteps H na vaddr vn (r.take p)) 0
    (fun t ht => by rw [Nat.zero_add]; exact naMsg_of_lt H ht)
  rw [Nat.zero_add, naNonceAt_zero, ← naCount_eq H na vaddr vn r p] at this
  exact this

/-- **At every point of a run, a nonce account's nonce is a link of its chain.** If the run
    starts from a state holding a nonce account `n` at `na` with `n.nonce = C.hash init`, whose
    vector `n.vector` holds the vector account `v`, then the state `s` after the run's first `p`
    steps holds at `na` a nonce account `n'` of the same vector whose nonce is link number
    `naCount na r p` (how many of those steps were over `na`) of the nonce-account chain
    (`Chain.lean`'s `naNonceAt`) whose messages and next keys are those of `r`'s steps over `na`,
    in order, and whose vector nonces are `n.vector`'s own nonce just before each of them
    (`naVn`, `na_input_at`). -/
theorem runSteps_na_nonce_at {init na : Bytes} {r : List SignerStep} {st : State} {n : NonceAcct}
    {v : VectorAcct} (hn : st.acct na = .nonce n) (hv : st.acct n.vector = .vector v)
    (hN : n.nonce = C.hash init) {p : Nat} {s : State} (hp : runSteps C (r.take p) st = .ok s) :
    ∃ n', s.acct na = .nonce n' ∧ n'.vector = n.vector ∧
      n'.nonce = naNonceAt C.hash init n.vector (naMsg C.hash na n.vector v.nonce r)
        (naKey C.hash na n.vector v.nonce r) (naVn C.hash na n.vector v.nonce r) (naCount na r p) := by
  obtain ⟨n', hn', hvec, hnn⟩ := runSteps_na_nonce hp hn hv
  exact ⟨n', hn', hvec, by rw [hnn, hN, naNonceAfter_take]⟩

/-- **What a step over a nonce account hashes.** Let a run `r` succeed from a state holding a
    nonce account `n` at `na` with `n.nonce = C.hash init`, whose vector `n.vector` holds `v`.
    Let the step `s` at index `p` be over `na`, and the state `t` after the first `p` steps hold
    the nonce account `n'` at `na` and the vector account `w` at `s.entry.vector`. Then
    `s.entry.vector = n.vector` (`state.rs:209-211`); `n'.nonce` is the chain's link number
    `c = naCount na r p` and `w.nonce` is its vector nonce number `c`; the inner bytes `s` hashes,
    `n'.nonce ‖ w.nonce` (`state.rs:218-221`), are the chain's inner input number `c`; and the
    outer bytes it hashes, `message ‖ SHA256(n'.nonce ‖ w.nonce) ‖ s.entry.vector ‖ next key`
    (`scheme.rs:155`), are the chain's input number `c + 1`. -/
theorem na_input_at {init na : Bytes} {r : List SignerStep} {st st' : State} {n : NonceAcct}
    {v : VectorAcct} (h : runSteps C r st = .ok st') (hn : st.acct na = .nonce n)
    (hv : st.acct n.vector = .vector v) (hN : n.nonce = C.hash init) {p : Nat} {s : SignerStep}
    (hp : r[p]? = some s) (hs : s.isOver na = true) {t : State} {n' : NonceAcct} {w : VectorAcct}
    (ht : runSteps C (r.take p) st = .ok t) (hn' : t.acct na = .nonce n')
    (hw : t.acct s.entry.vector = .vector w) :
    s.entry.vector = n.vector ∧
      n'.nonce = naNonceAt C.hash init n.vector (naMsg C.hash na n.vector v.nonce r)
        (naKey C.hash na n.vector v.nonce r) (naVn C.hash na n.vector v.nonce r) (naCount na r p) ∧
      w.nonce = naVn C.hash na n.vector v.nonce r (naCount na r p) ∧
      n'.nonce ++ w.nonce = naInnerAt C.hash init n.vector (naMsg C.hash na n.vector v.nonce r)
        (naKey C.hash na n.vector v.nonce r) (naVn C.hash na n.vector v.nonce r) (naCount na r p) ∧
      s.message ++ C.hash (n'.nonce ++ w.nonce) ++ s.entry.vector ++ s.entry.nextKey =
        naInputAt C.hash init n.vector (naMsg C.hash na n.vector v.nonce r)
          (naKey C.hash na n.vector v.nonce r) (naVn C.hash na n.vector v.nonce r)
          (naCount na r p + 1) := by
  obtain ⟨t₀, t₀', ht₀, hst⟩ := runSteps_ok_at h hp
  have := runSteps_det ht₀ ht
  subst this
  obtain ⟨v₀, n₀, _, -, hn₀, hvec₀, -⟩ := advanceEntry_nonceAcct hst (SignerStep.isOver_iff.mp hs)
  rw [hn'] at hn₀
  cases hn₀
  obtain ⟨n₁, hn₁, hvec₁, hnn₁⟩ := runSteps_na_nonce_at (init := init) hn hv hN ht
  rw [hn'] at hn₁
  cases hn₁
  have hsv : s.entry.vector = n.vector := hvec₀.symm.trans hvec₁
  obtain ⟨w₁, hw₁, hwn₁⟩ := runSteps_own_nonce ht hv
  rw [← hsv, hw] at hw₁
  cases hw₁
  obtain ⟨hmsg, hkey, hvn⟩ := naMsg_at C.hash (vaddr := n.vector) (vn := v.nonce) hp hs
  refine ⟨hsv, hnn₁, by rw [hvn, hwn₁], ?_, ?_⟩
  · rw [naInnerAt, ← hnn₁, hvn, hwn₁]
  · rw [hsv, naInputAt, hmsg, hkey, hvn, ← hwn₁]
    simp only [naNonceAt] at hnn₁
    rw [hnn₁]

/-- **Each step over a nonce account is one step of its chain.** Under `na_input_at`'s
    hypotheses (the step `s` at index `p` over `na`), the state `t` after the first `p` steps
    holds a nonce account `n'` at `na` and a vector account `w` at `s.entry.vector`, and
    `C.verify` accepted `s`'s signature under `w`'s scheme and key over `signed` of the chain's
    link number `naCount na r p + 1` (`advance.rs:125-128`, `scheme.rs:155-157`). That link is
    `na`'s nonce after the step (`runSteps_na_nonce_at` at `p + 1`, with
    `naCount_succ_of_over`). -/
theorem runSteps_na_step {init na : Bytes} {r : List SignerStep} {st st' : State} {n : NonceAcct}
    {v : VectorAcct} (h : runSteps C r st = .ok st') (hn : st.acct na = .nonce n)
    (hv : st.acct n.vector = .vector v) (hN : n.nonce = C.hash init) {p : Nat} {s : SignerStep}
    (hp : r[p]? = some s) (hs : s.isOver na = true) :
    ∃ t n' w, runSteps C (r.take p) st = .ok t ∧ t.acct na = .nonce n' ∧
      t.acct s.entry.vector = .vector w ∧
      C.verify w.scheme w.key
        (signed (naNonceAt C.hash init n.vector (naMsg C.hash na n.vector v.nonce r)
          (naKey C.hash na n.vector v.nonce r) (naVn C.hash na n.vector v.nonce r)
          (naCount na r p + 1))) s.entry.sig = true := by
  obtain ⟨t, t', ht, hst⟩ := runSteps_ok_at h hp
  obtain ⟨w, n', _, hw, hn', -, -, hver, -⟩ :=
    advanceEntry_nonceAcct hst (SignerStep.isOver_iff.mp hs)
  obtain ⟨-, -, -, -, hin⟩ := na_input_at h hn hv hN hp hs ht hn' hw
  refine ⟨t, n', w, ht, hn', hw, ?_⟩
  rw [naNonceAt, ← hin]
  exact hver

/-- `Chain.lean`'s `NaShape` for the nonce account's chain in the run `r`, from the lengths the
    program fixes: SHA-256 outputs 32 bytes; the creation input `"nonce" ‖ address ‖ slot-hash
    entry` is 77 bytes (`state.rs:181`, `length_naGenesis`); the vector's address is 32 bytes;
    every message is 32 bytes. -/
theorem naShape {init na vaddr vn : Bytes} {r : List SignerStep}
    (hH : ∀ x, (C.hash x).length = 32) (hinit : init.length = 77) (hva : vaddr.length = 32)
    (hm : ∀ s ∈ r, s.message.length = 32) :
    NaShape C.hash init vaddr (naMsg C.hash na vaddr vn r) where
  hash32 := hH
  init77 := hinit
  vaddr32 := hva
  msg32 i := by
    unfold naMsg
    cases h : (naSteps C.hash na vaddr vn r)[i]? with
    | none => simp [zero32]
    | some x =>
      have hx := (List.mem_filter.mp (List.mem_of_getElem? h)).1
      have : x.1 ∈ r := by
        rw [← withOwnNonce_map_fst C.hash vaddr vn r]
        exact List.mem_map_of_mem hx
      simpa using hm x.1 this

/-- **Within one life, a nonce account's nonce never comes back** (run level;
    `advance.rs:35-37`). Take a run `r` that succeeds from a state holding a nonce account `n` at
    `na` with `n.nonce = C.hash init`, whose vector `n.vector` holds `v`; the program's lengths
    (`naShape`); and `NoCollisionOn` over the inputs `na`'s chain hashed in `r` (`naInputs`:
    `init` and the outer and inner bytes each step over `na` hashed; since `r` succeeds,
    `mem_naInputs` shows it holds nothing else). If the states after the first `p` and the first
    `q` steps hold at `na` nonce accounts with the same nonce, then as many of the first `p`
    steps as of the first `q` were over `na`. -/
theorem runSteps_na_nonce_never_repeats {init na : Bytes} {r : List SignerStep} {st st' : State}
    {n : NonceAcct} {v : VectorAcct} (hH : ∀ x, (C.hash x).length = 32)
    (hinit : init.length = 77) (hva : n.vector.length = 32) (hm : ∀ s ∈ r, s.message.length = 32)
    (_h : runSteps C r st = .ok st') (hn : st.acct na = .nonce n) (hv : st.acct n.vector = .vector v) (hN : n.nonce = C.hash init)
    (hnc : NoCollisionOn C.hash (naInputs C.hash init na n.vector v.nonce r))
    {p q : Nat} {sp sq : State} (hp : runSteps C (r.take p) st = .ok sp)
    (hq : runSteps C (r.take q) st = .ok sq) {np nq : NonceAcct}
    (hnp : sp.acct na = .nonce np) (hnq : sq.acct na = .nonce nq) (heq : np.nonce = nq.nonce) :
    naCount na r p = naCount na r q := by
  obtain ⟨np', hnp', -, hp'⟩ := runSteps_na_nonce_at (init := init) hn hv hN hp
  obtain ⟨nq', hnq', -, hq'⟩ := runSteps_na_nonce_at (init := init) hn hv hN hq
  rw [hnp] at hnp'
  cases hnp'
  rw [hnq] at hnq'
  cases hnq'
  have hlen := length_naSteps C.hash na n.vector v.nonce r
  exact na_nonceAt_inj (naShape hH hinit hva hm) hnc (by rw [hlen]; exact naCount_le na r p)
    (by rw [hlen]; exact naCount_le na r q) (hp'.symm.trans (heq.trans hq'))

/-- **Once moved, a nonce account's nonce never returns** (`runSteps_na_nonce_never_repeats`,
    restated). Under the same hypotheses (the run `r` succeeds), if a step at index `i` with
    `p ≤ i < q` is over `na`, then `na`'s nonce after the first `p` steps differs from its nonce
    after the first `q`. -/
theorem runSteps_na_nonce_moves {init na : Bytes} {r : List SignerStep} {st st' : State}
    {n : NonceAcct} {v : VectorAcct} (hH : ∀ x, (C.hash x).length = 32)
    (hinit : init.length = 77) (hva : n.vector.length = 32) (hm : ∀ s ∈ r, s.message.length = 32)
    (h : runSteps C r st = .ok st') (hn : st.acct na = .nonce n) (hv : st.acct n.vector = .vector v) (hN : n.nonce = C.hash init)
    (hnc : NoCollisionOn C.hash (naInputs C.hash init na n.vector v.nonce r))
    {p i q : Nat} (hpi : p ≤ i) (hiq : i < q) {s : SignerStep} (hi : r[i]? = some s)
    (hs : s.isOver na = true) {sp sq : State} (hp : runSteps C (r.take p) st = .ok sp)
    (hq : runSteps C (r.take q) st = .ok sq) {np nq : NonceAcct}
    (hnp : sp.acct na = .nonce np) (hnq : sq.acct na = .nonce nq) : np.nonce ≠ nq.nonce := by
  intro heq
  have h₀ := runSteps_na_nonce_never_repeats hH hinit hva hm h hn hv hN hnc hp hq hnp hnq heq
  have h₁ := naCount_mono na r hpi
  have h₂ := naCount_succ_of_over hi hs
  have h₃ := naCount_mono na r (show i + 1 ≤ q by omega)
  omega

/-- **No authorization over a nonce account lands twice** (run level). Under the hypotheses of
    `runSteps_na_nonce_never_repeats`, for a run `r` that succeeds, take two steps `s₁`, `s₂` at
    indices `p < q`, both over `na`, and the states `t₁`, `t₂` before them, holding the nonce
    accounts `n₁`, `n₂` at `na` and the vector accounts `w₁`, `w₂` at the steps' vectors. The
    bytes the two steps verify a signature over, `signed` of
    `SHA256(message ‖ SHA256(nonce account's nonce ‖ vector's own nonce) ‖ vector ‖ next key)`
    (`advance.rs:125-128`, `scheme.rs:155-157`; `runSteps_na_step`), differ. -/
theorem runSteps_na_no_replay {init na : Bytes} {r : List SignerStep} {st st' : State}
    {n : NonceAcct} {v : VectorAcct} (hH : ∀ x, (C.hash x).length = 32)
    (hinit : init.length = 77) (hva : n.vector.length = 32) (hm : ∀ s ∈ r, s.message.length = 32)
    (h : runSteps C r st = .ok st')
    (hn : st.acct na = .nonce n) (hv : st.acct n.vector = .vector v) (hN : n.nonce = C.hash init)
    (hnc : NoCollisionOn C.hash (naInputs C.hash init na n.vector v.nonce r))
    {p q : Nat} (hpq : p < q) {s₁ s₂ : SignerStep} (h₁ : r[p]? = some s₁) (h₂ : r[q]? = some s₂)
    (ho₁ : s₁.isOver na = true) (ho₂ : s₂.isOver na = true) {t₁ t₂ : State}
    {n₁ n₂ : NonceAcct} {w₁ w₂ : VectorAcct}
    (ht₁ : runSteps C (r.take p) st = .ok t₁) (hn₁ : t₁.acct na = .nonce n₁)
    (hw₁ : t₁.acct s₁.entry.vector = .vector w₁)
    (ht₂ : runSteps C (r.take q) st = .ok t₂) (hn₂ : t₂.acct na = .nonce n₂)
    (hw₂ : t₂.acct s₂.entry.vector = .vector w₂) :
    signed (digestOf C s₁.message (signedNonce C n₁.nonce w₁.nonce) s₁.entry.vector
        s₁.entry.nextKey) ≠
      signed (digestOf C s₂.message (signedNonce C n₂.nonce w₂.nonce) s₂.entry.vector
        s₂.entry.nextKey) := by
  intro heq
  have hd := signed_injective heq
  obtain ⟨-, -, -, -, hin₁⟩ := na_input_at h hn hv hN h₁ ho₁ ht₁ hn₁ hw₁
  obtain ⟨-, -, -, -, hin₂⟩ := na_input_at h hn hv hN h₂ ho₂ ht₂ hn₂ hw₂
  have hc₁ := naCount_succ_of_over h₁ ho₁
  have hc₂ := naCount_mono na r (show p + 1 ≤ q by omega)
  have hc₃ := naCount_succ_of_over h₂ ho₂
  have hle := naCount_le na r (q + 1)
  have hlen := length_naSteps C.hash na n.vector v.nonce r
  simp only [digestOf, signedNonce] at hd
  rw [hin₁, hin₂] at hd
  exact na_nonce_never_repeats (naShape hH hinit hva hm) hnc (naCount na r p + 1)
    (naCount na r q + 1) (by omega) (by omega) hd

/-- **`naInputs` holds only inputs the run hashed.** If a run `r` succeeds from a state holding
    a nonce account `n` at `na` with `n.nonce = C.hash init`, whose vector holds `v`, every
    element of `naInputs C.hash init na n.vector v.nonce r` is `init`, or one of the two inputs
    some step of `r` over `na` hashed: the inner `nonce account's nonce ‖ vector's own nonce`
    (`state.rs:218-221`), or the outer `message ‖ SHA256(inner) ‖ vector ‖ next key`
    (`scheme.rs:155`), with the nonces held in the state before that step. -/
theorem mem_naInputs {init na : Bytes} {r : List SignerStep} {st st' : State} {n : NonceAcct}
    {v : VectorAcct} (h : runSteps C r st = .ok st') (hn : st.acct na = .nonce n)
    (hv : st.acct n.vector = .vector v) (hN : n.nonce = C.hash init) {x : Bytes}
    (hx : x ∈ naInputs C.hash init na n.vector v.nonce r) :
    x = init ∨ ∃ p s t n' w, r[p]? = some s ∧ s.isOver na = true ∧
      runSteps C (r.take p) st = .ok t ∧ t.acct na = .nonce n' ∧
      t.acct s.entry.vector = .vector w ∧
      (x = s.message ++ C.hash (n'.nonce ++ w.nonce) ++ s.entry.vector ++ s.entry.nextKey ∨
        x = n'.nonce ++ w.nonce) := by
  -- the step over `na` that is `na`'s step number `j`, with what it read and hashed
  have step : ∀ j, j < (naSteps C.hash na n.vector v.nonce r).length →
      ∃ p s t n' w, r[p]? = some s ∧ s.isOver na = true ∧
        runSteps C (r.take p) st = .ok t ∧ t.acct na = .nonce n' ∧
        t.acct s.entry.vector = .vector w ∧ naCount na r p = j := by
    intro j hj
    obtain ⟨p, hp, hc⟩ := filter_index (fun x : SignerStep × Bytes => x.1.isOver na)
      (withOwnNonce C.hash n.vector v.nonce r) j hj
    obtain ⟨y, hy⟩ : ∃ y, (naSteps C.hash na n.vector v.nonce r)[j]? = some y :=
      ⟨_, List.getElem?_eq_getElem hj⟩
    have hWp : (withOwnNonce C.hash n.vector v.nonce r)[p]? = some y := hp.trans hy
    have hover : y.1.isOver na = true := (List.mem_filter.mp (List.mem_of_getElem? hy)).2
    rw [withOwnNonce_getElem?] at hWp
    cases hrp : r[p]? with
    | none => rw [hrp] at hWp; cases hWp
    | some s =>
      rw [hrp] at hWp
      simp only [Option.map_some, Option.some.injEq] at hWp
      subst hWp
      obtain ⟨t, ht⟩ := runSteps_take h p
      obtain ⟨t₀, t₀', ht₀, hst⟩ := runSteps_ok_at h hrp
      have := runSteps_det ht₀ ht
      subst this
      obtain ⟨w, n', _, hw, hn', -⟩ := advanceEntry_nonceAcct hst (SignerStep.isOver_iff.mp hover)
      refine ⟨p, s, t₀, n', w, hrp, hover, ht₀, hn', hw, ?_⟩
      rw [naCount_eq C.hash na n.vector v.nonce r p, naSteps, withOwnNonce_take]
      exact hc
  unfold naInputs naRunInputs at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hi
    cases i with
    | zero => exact .inl rfl
    | succ j =>
      right
      obtain ⟨p, s, t, n', w, hrp, hover, ht, hn', hw, hc⟩ := step j (by omega)
      obtain ⟨-, -, -, -, hin⟩ := na_input_at h hn hv hN hrp hover ht hn' hw
      refine ⟨p, s, t, n', w, hrp, hover, ht, hn', hw, .inl ?_⟩
      rw [hin, hc]
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hj
    right
    obtain ⟨p, s, t, n', w, hrp, hover, ht, hn', hw, hc⟩ := step j hj
    obtain ⟨-, -, -, hinner, -⟩ := na_input_at h hn hv hN hrp hover ht hn' hw
    refine ⟨p, s, t, n', w, hrp, hover, ht, hn', hw, .inr ?_⟩
    rw [hinner, hc]

end Na

/-! ## Two lives, run level

`Chain.lean`'s `chains_disjoint` and `na_chains_disjoint`, applied to two runs. Each run is one
life of its account: it starts from a state where the account's nonce is `C.hash` of a creation
input. Two lives whose creation inputs differ never hold the same nonce, at any point of either
run. Which runs are two lives of one address, and why their creation inputs differ, is outside
this file: `VectorModel/Lifecycle.lean` proves that with the proposed fix two creations of one
address use different creation inputs (`fixed_creation_inputs_differ`), and projects each life
of a lifecycle run onto its chain to conclude that two lives never share a nonce
(`fixed_lives_never_share_a_nonce`). -/

section Lives

variable {C : Crypto}

/-- **Two lives with different creation inputs never share an own nonce** (run level). Take two
    runs `r₁`, `r₂` that succeed, from states holding vector accounts at `a₁` and `a₂` whose
    nonces are `C.hash init₁` and `C.hash init₂`, with the program's lengths (`ownShape`),
    `init₁ ≠ init₂`, and `NoCollisionOn` over the inputs both chains hashed (`ownInputs` of each;
    both runs succeed, so `mem_ownInputs` shows they hold nothing else). Then the own nonce `a₁`
    holds after any prefix of `r₁` differs from the one `a₂` holds after any prefix of `r₂`. In
    particular the digests their own-nonce steps sign over, the nonces those steps install
    (`runSteps_own_step`), differ. The addresses may be equal: two lives of one address are the
    case "never starts from a nonce it held before" is about (`state.rs:36-38`,
    `Readme.md:333`). -/
theorem runSteps_lives_disjoint {init₁ init₂ a₁ a₂ : Bytes} {r₁ r₂ : List SignerStep}
    {st₁ st₁' st₂ st₂' : State} {v₁ v₂ : VectorAcct} (hH : ∀ x, (C.hash x).length = 32)
    (hinit₁ : init₁.length = 72) (hinit₂ : init₂.length = 72) (ha₁ : a₁.length = 32)
    (ha₂ : a₂.length = 32) (hmsg₁ : ∀ s ∈ r₁, s.message.length = 32)
    (hmsg₂ : ∀ s ∈ r₂, s.message.length = 32) (hinit : init₁ ≠ init₂)
    (_h₁ : runSteps C r₁ st₁ = .ok st₁') (_h₂ : runSteps C r₂ st₂ = .ok st₂')
    (hv₁ : st₁.acct a₁ = .vector v₁) (hn₁ : v₁.nonce = C.hash init₁)
    (hv₂ : st₂.acct a₂ = .vector v₂) (hn₂ : v₂.nonce = C.hash init₂)
    (hnc : NoCollisionOn C.hash (ownInputs C.hash init₁ a₁ r₁ ++ ownInputs C.hash init₂ a₂ r₂))
    {p q : Nat} {t₁ t₂ : State} {w₁ w₂ : VectorAcct}
    (ht₁ : runSteps C (r₁.take p) st₁ = .ok t₁) (hw₁ : t₁.acct a₁ = .vector w₁)
    (ht₂ : runSteps C (r₂.take q) st₂ = .ok t₂) (hw₂ : t₂.acct a₂ = .vector w₂) :
    w₁.nonce ≠ w₂.nonce := by
  obtain ⟨w₁', hw₁', hwn₁⟩ := runSteps_own_nonce_at hv₁ hn₁ ht₁
  obtain ⟨w₂', hw₂', hwn₂⟩ := runSteps_own_nonce_at hv₂ hn₂ ht₂
  rw [hw₁] at hw₁'
  cases hw₁'
  rw [hw₂] at hw₂'
  cases hw₂'
  rw [hwn₁, hwn₂]
  exact chains_disjoint (ownShape hH hinit₁ ha₁ hmsg₁) (ownShape hH hinit₂ ha₂ hmsg₂) hinit hnc
    _ _ (ownCount_le a₁ r₁ p) (ownCount_le a₂ r₂ q)

/-- **Two lives of nonce accounts with different creation inputs never share a nonce** (run
    level, `state.rs:155-157`, `Readme.md:423`). `runSteps_lives_disjoint` for nonce accounts:
    two runs that succeed, from states holding nonce accounts `n₁` at `na₁` and `n₂` at `na₂`
    whose nonces are `C.hash init₁` and `C.hash init₂` (77-byte creation inputs,
    `length_naGenesis`), `init₁ ≠ init₂`, 32-byte vector addresses and messages, and
    `NoCollisionOn` over the outer and inner inputs both chains hashed (`naInputs` of each,
    `mem_naInputs`). The nonce `na₁` holds after any prefix of `r₁` differs from the one `na₂`
    holds after any prefix of `r₂`. -/
theorem runSteps_na_lives_disjoint {init₁ init₂ na₁ na₂ : Bytes} {r₁ r₂ : List SignerStep}
    {st₁ st₁' st₂ st₂' : State} {n₁ n₂ : NonceAcct} {v₁ v₂ : VectorAcct}
    (hH : ∀ x, (C.hash x).length = 32) (hinit₁ : init₁.length = 77) (hinit₂ : init₂.length = 77)
    (hva₁ : n₁.vector.length = 32) (hva₂ : n₂.vector.length = 32)
    (hmsg₁ : ∀ s ∈ r₁, s.message.length = 32) (hmsg₂ : ∀ s ∈ r₂, s.message.length = 32)
    (hinit : init₁ ≠ init₂)
    (_h₁ : runSteps C r₁ st₁ = .ok st₁') (_h₂ : runSteps C r₂ st₂ = .ok st₂')
    (hn₁ : st₁.acct na₁ = .nonce n₁) (hv₁ : st₁.acct n₁.vector = .vector v₁)
    (hN₁ : n₁.nonce = C.hash init₁)
    (hn₂ : st₂.acct na₂ = .nonce n₂) (hv₂ : st₂.acct n₂.vector = .vector v₂)
    (hN₂ : n₂.nonce = C.hash init₂)
    (hnc : NoCollisionOn C.hash (naInputs C.hash init₁ na₁ n₁.vector v₁.nonce r₁ ++
      naInputs C.hash init₂ na₂ n₂.vector v₂.nonce r₂))
    {p q : Nat} {t₁ t₂ : State} {x₁ x₂ : NonceAcct}
    (ht₁ : runSteps C (r₁.take p) st₁ = .ok t₁) (hx₁ : t₁.acct na₁ = .nonce x₁)
    (ht₂ : runSteps C (r₂.take q) st₂ = .ok t₂) (hx₂ : t₂.acct na₂ = .nonce x₂) :
    x₁.nonce ≠ x₂.nonce := by
  obtain ⟨x₁', hx₁', -, hxn₁⟩ := runSteps_na_nonce_at (init := init₁) hn₁ hv₁ hN₁ ht₁
  obtain ⟨x₂', hx₂', -, hxn₂⟩ := runSteps_na_nonce_at (init := init₂) hn₂ hv₂ hN₂ ht₂
  rw [hx₁] at hx₁'
  cases hx₁'
  rw [hx₂] at hx₂'
  cases hx₂'
  rw [hxn₁, hxn₂]
  have hl₁ := length_naSteps C.hash na₁ n₁.vector v₁.nonce r₁
  have hl₂ := length_naSteps C.hash na₂ n₂.vector v₂.nonce r₂
  exact na_chains_disjoint (naShape hH hinit₁ hva₁ hmsg₁) (naShape hH hinit₂ hva₂ hmsg₂) hinit hnc
    _ _ (by rw [hl₁]; exact naCount_le na₁ r₁ p) (by rw [hl₂]; exact naCount_le na₂ r₂ q)

end Lives

/-! ## What a step hashes, as a function of the state -/

/-- The nonce-account nonce that the entry `e` signs over in the state `t`
    (`advance.rs:124-128`): `none` over its vector's own nonce, `some n.nonce` over the nonce
    account `n` that `t` holds at `e.nonceAcct`. -/
def naNonceIn (t : State) (e : Entry) : Option Bytes :=
  match e.nonceAcct with
  | none => none
  | some na =>
    match t.acct na with
    | .nonce n => some n.nonce
    | _ => none

/-- The own nonce of the vector account at `a` in `t` (`[]` when `t` holds none there). -/
def ownNonceIn (t : State) (a : Bytes) : Bytes :=
  match t.acct a with
  | .vector v => v.nonce
  | _ => []

/-- The bytes that the entry `e`, with message `m`, hashes into its digest in the state `t` when
    it succeeds there (`scheme.rs:155`, `advance.rs:124-133`): `m ‖ over ‖ e.vector ‖ e.nextKey`,
    where `over` is the vector's own nonce, or, over a nonce account, `SHA256(nonce account's
    nonce ‖ own nonce)` (`overNonce`). `advanceEntry_signs_entryInput` shows a successful entry
    verified a signature over `signed` of their hash. An entry that fails hashes nothing
    (`advance.rs:117-123` borrow both accounts before `scheme.rs:155`); this definition is then
    only a value. -/
def entryInput (H : Bytes → Bytes) (m : Bytes) (t : State) (e : Entry) : Bytes :=
  m ++ overNonce H (ownNonceIn t e.vector) (naNonceIn t e) ++ e.vector ++ e.nextKey

/-- The inner bytes the entry `e` hashes in `t` when it is over a nonce account and succeeds:
    `nonce account's nonce ‖ own nonce` (`state.rs:218-221`); none over the own nonce. -/
def entryInner (t : State) (e : Entry) : List Bytes :=
  (naNonceIn t e).toList.map (· ++ ownNonceIn t e.vector)

section Hashes

variable {C : Crypto}

/-- **What a successful entry signed, as a function of the state.** If an entry with message `m`
    succeeds from `t`, then `t` holds a vector account `w` at `e.vector`, and `C.verify` accepted
    `e.sig` under `w`'s scheme and key over `signed (C.hash (entryInput C.hash m t e))`. -/
theorem advanceEntry_signs_entryInput {m : Bytes} {slot : Nat} {t t' : State} {e : Entry}
    (h : advanceEntry C m slot t e = .ok t') :
    ∃ w, t.acct e.vector = .vector w ∧
      C.verify w.scheme w.key (signed (C.hash (entryInput C.hash m t e))) e.sig = true := by
  cases hna : e.nonceAcct with
  | none =>
    obtain ⟨w, _, hw, hver, -, -⟩ := advanceEntry_own h hna
    refine ⟨w, hw, ?_⟩
    simp only [entryInput, ownNonceIn, naNonceIn, hw, hna, overNonce]
    exact hver
  | some na =>
    obtain ⟨w, n, _, hw, hn, -, -, hver, -⟩ := advanceEntry_nonceAcct h hna
    refine ⟨w, hw, ?_⟩
    simp only [entryInput, ownNonceIn, naNonceIn, hw, hna, hn, overNonce]
    exact hver

/-- Over the own nonce, `entryInput` is `message ‖ own nonce ‖ address ‖ next key`. -/
theorem entryInput_own {H : Bytes → Bytes} {m : Bytes} {t : State} {e : Entry} {w : VectorAcct}
    (hno : e.nonceAcct = none) (hw : t.acct e.vector = .vector w) :
    entryInput H m t e = m ++ w.nonce ++ e.vector ++ e.nextKey := by
  simp only [entryInput, ownNonceIn, naNonceIn, hw, hno, overNonce]

/-- Over the nonce account `na`, `entryInput` is
    `message ‖ SHA256(nonce account's nonce ‖ own nonce) ‖ address ‖ next key`. -/
theorem entryInput_na {H : Bytes → Bytes} {m : Bytes} {t : State} {e : Entry} {na : Bytes}
    {n : NonceAcct} {w : VectorAcct} (hna : e.nonceAcct = some na) (hn : t.acct na = .nonce n)
    (hw : t.acct e.vector = .vector w) :
    entryInput H m t e = m ++ H (n.nonce ++ w.nonce) ++ e.vector ++ e.nextKey := by
  simp only [entryInput, ownNonceIn, naNonceIn, hw, hna, hn, overNonce]

end Hashes

/-! ## What a key holder signed

`Chain.lean`'s lemmas start from equal digests. Here the step from "the program accepted a
signature" to "the key's holder signed exactly this" is made. Beyond `NoCollisionOn`, it needs one
hypothesis: that the message a step verified a signature over is among the messages the holder
signed. That is an event about the run, "no forgery at this verification", not a property of the
verifier. For a key that has a secret key, a real scheme's verifier accepts signatures over every
message, so the global form of the hypothesis, `IdealVerifier`, holds for no real scheme
(`not_idealVerifier_of_complete`). What unforgeability (EUF-CMA) and the holder keeping the key
make overwhelmingly likely, for a run an efficient adversary produces, is the event about the
finitely many verifications the run made: per entry, the `hlog` hypotheses below; per run,
`RunSignedOnly`. It is an assumption, never derived here: the model's `verify` is an arbitrary
function.

The `"vector:"` prefix (`scheme.rs:11-14`) shows up only in `signed_input_mem_multi`. With the
holder's log made of Vector authorizations alone (`signedLog C X`), the hypothesis already says
that every Vector verification under the key was over one of them; `signed_injective` holds for
any prefix. The prefix matters for a key also used for other purposes, whose other signatures
must not verify as Vector authorizations: that is what `signed_input_mem_multi` assumes of them. -/

/-- What a key holder who authorized the inputs `X` signed: `"vector:" ‖ SHA256(x)` for each
    `x ∈ X` (`scheme.rs:19-26, 155`). -/
def signedLog (C : Crypto) (X : List Bytes) : List Bytes :=
  X.map fun x => signed (C.hash x)

/-- **No forgery under one key, in one run.** Every message that a successful step of the run `r`
    from `st` verified a signature over, under the scheme `s` and key `k` the step's vector held
    just before it, is in `log`. That message is `signed (SHA256 (entryInput …))`, computed from
    the state the step ran in (`advanceEntry_signs_entryInput`). This is an event about the
    verifications the run made, not a property of the verifier, and unlike `IdealVerifier` it can
    hold for a verifier that accepts signatures over every message (`BridgeExamples`). With `log`
    the messages the key's holder signed, it is what EUF-CMA and the holder keeping the key make
    overwhelmingly likely for a run an efficient adversary produces. It is an assumption, never
    derived here. -/
def RunSignedOnly (C : Crypto) (r : List SignerStep) (st : State) (s : Scheme) (k : Bytes)
    (log : List Bytes) : Prop :=
  ∀ p sp t t' w, r[p]? = some sp → runSteps C (r.take p) st = .ok t →
    advanceEntry C sp.message sp.slot t sp.entry = .ok t' →
    t.acct sp.entry.vector = .vector w → w.scheme = s → w.key = k →
    signed (C.hash (entryInput C.hash sp.message t sp.entry)) ∈ log

/-- **An idealized verifier**, for one key and one log: every message on which `C.verify` accepts
    any signature under `s` and `k` is in `log`. **No real verifier satisfies it** for a key that
    has a secret key: the holder can sign every message, so infinitely many messages verify and no
    finite log holds them (`not_idealVerifier_of_complete`). It describes a stand-in verifier that
    accepts nothing but the logged messages, such as `VectorFixtures`' `oracle`, and is kept only
    as a sufficient condition for `RunSignedOnly` (`RunSignedOnly.of_idealVerifier`). -/
def IdealVerifier (C : Crypto) (s : Scheme) (k : Bytes) (log : List Bytes) : Prop :=
  ∀ msg sig, C.verify s k msg sig = true → msg ∈ log

/-- The length of the longest element of `log` (0 when it is empty). -/
def maxLength (log : List Bytes) : Nat := log.foldr (fun x n => max x.length n) 0

theorem length_le_maxLength : ∀ {log : List Bytes} {x : Bytes}, x ∈ log → x.length ≤ maxLength log
  | [], _, h => absurd h List.not_mem_nil
  | y :: ys, x, h => by
    simp only [maxLength, List.foldr_cons] at *
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (length_le_maxLength h) (Nat.le_max_right _ _)

/-- One authorization as a key holder signs it (`scheme.rs:155`): a message, what it is over (a
    vector's own nonce, or a signed nonce over a nonce account), an address and a next key. -/
structure Auth where
  message : Bytes
  over : Bytes
  addr : Bytes
  nextKey : Bytes

/-- The bytes an authorization's digest hashes: `message ‖ over ‖ addr ‖ next key`. -/
def Auth.input (x : Auth) : Bytes := x.message ++ x.over ++ x.addr ++ x.nextKey

/-- An authorization over a nonce account as its signer makes it: the message, the nonce
    account's nonce, the vector's own nonce, the vector's address and the next key. Its digest
    takes `SHA256(nonce account's nonce ‖ vector's own nonce)` in place of a nonce
    (`state.rs:218-221`). -/
structure NaAuth where
  message : Bytes
  naNonce : Bytes
  vNonce : Bytes
  addr : Bytes
  nextKey : Bytes

/-- The inner bytes a nonce-account authorization hashes: `nonce account's nonce ‖ own nonce`. -/
def NaAuth.inner (x : NaAuth) : Bytes := x.naNonce ++ x.vNonce

/-- The outer bytes it hashes: `message ‖ SHA256(inner) ‖ address ‖ next key`. -/
def NaAuth.input (H : Bytes → Bytes) (x : NaAuth) : Bytes :=
  x.message ++ H x.inner ++ x.addr ++ x.nextKey

section Signed

variable {C : Crypto}

/-- **No complete verifier is ideal.** If every message of Vector's form, `signed d`, has some
    signature that `C.verify` accepts under `s` and `k` (as for every key of a real scheme whose
    holder can sign), then `IdealVerifier C s k log` fails for every finite `log`. -/
theorem not_idealVerifier_of_complete {s : Scheme} {k : Bytes}
    (hc : ∀ d, ∃ sig, C.verify s k (signed d) sig = true) (log : List Bytes) :
    ¬ IdealVerifier C s k log := by
  intro hu
  obtain ⟨sig, hsig⟩ := hc (List.replicate (maxLength log + 1) 0)
  have h := length_le_maxLength (hu _ _ hsig)
  simp [signed] at h
  omega

/-- An idealized verifier gives `RunSignedOnly`, for every run. -/
theorem RunSignedOnly.of_idealVerifier {r : List SignerStep} {st : State} {s : Scheme}
    {k : Bytes} {log : List Bytes} (hu : IdealVerifier C s k log) :
    RunSignedOnly C r st s k log := by
  intro p sp t t' w _ _ hst hw hs hk
  obtain ⟨w', hw', hver⟩ := advanceEntry_signs_entryInput hst
  rw [hw] at hw'
  cases hw'
  rw [hs, hk] at hver
  exact hu _ _ hver

/-- **A logged verification names an input the holder signed.** If the message
    `signed (SHA256 y)` that a verification accepted is among those signed by a holder who
    authorized the inputs `X` (`hlog`), and `NoCollisionOn` holds over `y` and `X`, then
    `y ∈ X`. -/
theorem signed_input_mem {y : Bytes} {X : List Bytes} (hlog : signed (C.hash y) ∈ signedLog C X)
    (hnc : NoCollisionOn C.hash (y :: X)) : y ∈ X := by
  obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hlog
  have := hnc x (List.mem_cons_of_mem _ hx) y List.mem_cons_self (signed_injective hxy)
  rw [← this]
  exact hx

/-- **What the `"vector:"` prefix is for: a key also used outside Vector** (`scheme.rs:11-13`,
    `Readme.md:144`). `signed_input_mem` for a holder who, besides the Vector authorizations `X`,
    signed messages `Y` for other purposes, none of them `"vector:"` followed by exactly 32 bytes.
    With SHA-256's 32-byte outputs, a verification of `signed (SHA256 y)` whose message the holder
    signed still names an input in `X`. Here the prefix and the digest's length do work: with an
    empty prefix, `hY` would forbid the holder ever to sign a bare 32-byte string, such as a login
    challenge. -/
theorem signed_input_mem_multi (hH : ∀ x, (C.hash x).length = 32) {y : Bytes} {X Y : List Bytes}
    (hlog : signed (C.hash y) ∈ signedLog C X ++ Y)
    (hY : ∀ m ∈ Y, ∀ d : Bytes, d.length = 32 → m ≠ signed d)
    (hnc : NoCollisionOn C.hash (y :: X)) : y ∈ X := by
  rcases List.mem_append.mp hlog with hx | hy
  · exact signed_input_mem hx hnc
  · exact absurd rfl (hY _ hy (C.hash y) (hH y))

/-- **An own-nonce step binds exactly what the holder signed.** If an entry over its vector's own
    nonce succeeds from a state holding the vector account `v` at `e.vector`, then `C.verify`
    accepted its signature under `v`'s scheme and key over `signed (SHA256 input)`, with `input`
    the bytes `message ‖ v.nonce ‖ e.vector ‖ next key` the step hashed (`scheme.rs:155-157`).
    If that verified message is one the holder signed for the inputs `X` (`hlog`: no forgery at
    this verification) and `NoCollisionOn` holds over `input` and `X`, then `input ∈ X`. -/
theorem own_step_signed {m : Bytes} {slot : Nat} {st st' : State} {e : Entry} {v : VectorAcct}
    {X : List Bytes} (h : advanceEntry C m slot st e = .ok st') (hno : e.nonceAcct = none)
    (hv : st.acct e.vector = .vector v)
    (hlog : signed (digestOf C m v.nonce e.vector e.nextKey) ∈ signedLog C X)
    (hnc : NoCollisionOn C.hash ((m ++ v.nonce ++ e.vector ++ e.nextKey) :: X)) :
    C.verify v.scheme v.key (signed (digestOf C m v.nonce e.vector e.nextKey)) e.sig = true ∧
      m ++ v.nonce ++ e.vector ++ e.nextKey ∈ X := by
  obtain ⟨v₀, _, hv₀, hver, -, -⟩ := advanceEntry_own h hno
  rw [hv] at hv₀
  cases hv₀
  exact ⟨hver, signed_input_mem hlog hnc⟩

/-- **A step over a nonce account binds exactly what the holder signed.** If an entry over the
    nonce account `na` succeeds from a state holding the vector account `v` at `e.vector` and the
    nonce account `n` at `na`, then `C.verify` accepted its signature under `v`'s scheme and key
    over `signed (SHA256 input)`, with `input` the bytes
    `message ‖ signedNonce n.nonce v.nonce ‖ e.vector ‖ next key` the step hashed
    (`advance.rs:124-128`, `scheme.rs:155`). If that verified message is one the holder signed
    for the inputs `X` (`hlog`) and `NoCollisionOn` holds over `input` and `X`, then
    `input ∈ X`. -/
theorem nonce_step_signed {m : Bytes} {slot : Nat} {st st' : State} {e : Entry} {na : Bytes}
    {v : VectorAcct} {n : NonceAcct} {X : List Bytes} (h : advanceEntry C m slot st e = .ok st')
    (hna : e.nonceAcct = some na) (hv : st.acct e.vector = .vector v) (hn : st.acct na = .nonce n)
    (hlog : signed (digestOf C m (signedNonce C n.nonce v.nonce) e.vector e.nextKey) ∈
      signedLog C X)
    (hnc : NoCollisionOn C.hash ((m ++ signedNonce C n.nonce v.nonce ++ e.vector ++ e.nextKey) :: X)) :
    C.verify v.scheme v.key
        (signed (digestOf C m (signedNonce C n.nonce v.nonce) e.vector e.nextKey)) e.sig = true ∧
      m ++ signedNonce C n.nonce v.nonce ++ e.vector ++ e.nextKey ∈ X := by
  obtain ⟨v₀, n₀, _, hv₀, hn₀, -, -, hver, -⟩ := advanceEntry_nonceAcct h hna
  rw [hv] at hv₀
  cases hv₀
  rw [hn] at hn₀
  cases hn₀
  exact ⟨hver, signed_input_mem hlog hnc⟩

/-- With 32-byte message, `over` and address fields, as every digest input of the program has
    (`scheme.rs:142-155`), an authorization's input fixes the authorization. -/
theorem Auth.input_inj {x y : Auth}
    (hx : x.message.length = 32 ∧ x.over.length = 32 ∧ x.addr.length = 32)
    (hy : y.message.length = 32 ∧ y.over.length = 32 ∧ y.addr.length = 32)
    (h : x.input = y.input) : x = y := by
  unfold Auth.input at h
  simp only [List.append_assoc] at h
  obtain ⟨h₁, h'⟩ := List.append_inj h (by rw [hx.1, hy.1])
  obtain ⟨h₂, h''⟩ := List.append_inj h' (by rw [hx.2.1, hy.2.1])
  obtain ⟨h₃, h₄⟩ := List.append_inj h'' (by rw [hx.2.2, hy.2.2])
  cases x
  cases y
  simp_all

/-- **The holder signed exactly (message, own nonce, address, next key).** `own_step_signed` for
    a holder who signed the authorizations `A` (32-byte message, `over` and address fields): if
    the message the step verified is one the holder signed (`hlog`), and the step's message, the
    vector's own nonce and its address are 32 bytes, the authorization
    `⟨message, v.nonce, e.vector, next key⟩` is one of `A`. -/
theorem own_step_signed_auth {m : Bytes} {slot : Nat} {st st' : State} {e : Entry}
    {v : VectorAcct} {A : List Auth} (h : advanceEntry C m slot st e = .ok st')
    (hno : e.nonceAcct = none) (hv : st.acct e.vector = .vector v)
    (hlog : signed (digestOf C m v.nonce e.vector e.nextKey) ∈ signedLog C (A.map Auth.input))
    (hnc : NoCollisionOn C.hash ((m ++ v.nonce ++ e.vector ++ e.nextKey) :: A.map Auth.input))
    (hA : ∀ x ∈ A, x.message.length = 32 ∧ x.over.length = 32 ∧ x.addr.length = 32)
    (hm : m.length = 32) (hvn : v.nonce.length = 32) (ha : e.vector.length = 32) :
    (⟨m, v.nonce, e.vector, e.nextKey⟩ : Auth) ∈ A := by
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp (own_step_signed h hno hv hlog hnc).2
  have : x = ⟨m, v.nonce, e.vector, e.nextKey⟩ := Auth.input_inj (hA x hx) ⟨hm, hvn, ha⟩ hxe
  rw [← this]
  exact hx

/-- **The holder signed exactly (message, signed nonce, address, next key).**
    `nonce_step_signed` for a holder who signed the authorizations `A` (32-byte message, `over`
    and address fields), when the message the step verified is one the holder signed (`hlog`),
    SHA-256 outputs 32 bytes and the step's message and vector address are 32 bytes. -/
theorem nonce_step_signed_auth {m : Bytes} {slot : Nat} {st st' : State} {e : Entry} {na : Bytes}
    {v : VectorAcct} {n : NonceAcct} {A : List Auth} (hH : ∀ x, (C.hash x).length = 32)
    (h : advanceEntry C m slot st e = .ok st') (hna : e.nonceAcct = some na)
    (hv : st.acct e.vector = .vector v) (hn : st.acct na = .nonce n)
    (hlog : signed (digestOf C m (signedNonce C n.nonce v.nonce) e.vector e.nextKey) ∈
      signedLog C (A.map Auth.input))
    (hnc : NoCollisionOn C.hash
      ((m ++ signedNonce C n.nonce v.nonce ++ e.vector ++ e.nextKey) :: A.map Auth.input))
    (hA : ∀ x ∈ A, x.message.length = 32 ∧ x.over.length = 32 ∧ x.addr.length = 32)
    (hm : m.length = 32) (ha : e.vector.length = 32) :
    (⟨m, signedNonce C n.nonce v.nonce, e.vector, e.nextKey⟩ : Auth) ∈ A := by
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp (nonce_step_signed h hna hv hn hlog hnc).2
  have : x = ⟨m, signedNonce C n.nonce v.nonce, e.vector, e.nextKey⟩ :=
    Auth.input_inj (hA x hx) ⟨hm, hH _, ha⟩ hxe
  rw [← this]
  exact hx

/-- **Over a nonce account, the holder signed exactly (message, nonce account's nonce, own nonce,
    address, next key).** If an entry over the nonce account `na` succeeds from a state holding
    the vector account `v` at `e.vector` and the nonce account `n` at `na`, the holder of `v`'s
    key signed the nonce-account authorizations `A` (outer inputs `NaAuth.input`; 32-byte
    message, nonce-account nonce and address), the message the step verified is one of theirs
    (`hlog`), SHA-256 outputs 32 bytes, the step's message, `n.nonce` and `e.vector` are 32
    bytes, and `NoCollisionOn` holds over the step's outer and inner inputs and the
    authorizations' outer and inner inputs, then `⟨message, n.nonce, v.nonce, e.vector, next key⟩`
    is one of `A`. -/
theorem nonce_step_signed_pins {m : Bytes} {slot : Nat} {st st' : State} {e : Entry}
    {na : Bytes} {v : VectorAcct} {n : NonceAcct} {A : List NaAuth}
    (hH : ∀ x, (C.hash x).length = 32) (h : advanceEntry C m slot st e = .ok st')
    (hna : e.nonceAcct = some na) (hv : st.acct e.vector = .vector v) (hn : st.acct na = .nonce n)
    (hlog : signed (digestOf C m (signedNonce C n.nonce v.nonce) e.vector e.nextKey) ∈
      signedLog C (A.map (NaAuth.input C.hash)))
    (hnc : NoCollisionOn C.hash
      ((m ++ signedNonce C n.nonce v.nonce ++ e.vector ++ e.nextKey) :: (n.nonce ++ v.nonce) ::
        (A.map (NaAuth.input C.hash) ++ A.map NaAuth.inner)))
    (hA : ∀ x ∈ A, x.message.length = 32 ∧ x.naNonce.length = 32 ∧ x.addr.length = 32)
    (hm : m.length = 32) (hnn : n.nonce.length = 32) (ha : e.vector.length = 32) :
    (⟨m, n.nonce, v.nonce, e.vector, e.nextKey⟩ : NaAuth) ∈ A := by
  have hmem := (nonce_step_signed h hna hv hn hlog (hnc.mono fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))).2
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hmem
  obtain ⟨hxm, hxn, hxa⟩ := hA x hx
  unfold NaAuth.input at hxe
  simp only [signedNonce, List.append_assoc] at hxe
  obtain ⟨h₁, h'⟩ := List.append_inj hxe (by rw [hxm, hm])
  obtain ⟨h₂, h''⟩ := List.append_inj h' (by rw [hH, hH])
  obtain ⟨h₃, h₄⟩ := List.append_inj h'' (by rw [hxa, ha])
  have hinner : x.inner = n.nonce ++ v.nonce :=
    hnc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map_of_mem hx)))) _
      (List.mem_cons_of_mem _ List.mem_cons_self) h₂
  unfold NaAuth.inner at hinner
  obtain ⟨h₅, h₆⟩ := List.append_inj hinner (by rw [hxn, hnn])
  have : x = ⟨m, n.nonce, v.nonce, e.vector, e.nextKey⟩ := by
    cases x
    simp_all
  rw [← this]
  exact hx

/-- **Every own-nonce step accepted one of its holder's authorizations, made over the own nonce
    at that point of the run** (run level, any authorizations). Take a run `r` that succeeds from
    a state holding a vector account `v` at `a` with `v.nonce = C.hash init`, SHA-256's 32-byte
    outputs, and the step `s` at index `p`, over `a`'s own nonce, with the state `t` before it
    holding `w` at `a`. Let the holder of `w`'s key have signed the authorizations `A`, any with
    32-byte message, `over` and address (pre-signed branches that were later orphaned,
    authorizations from other lives of the address or for other accounts included), and let the
    run have no forgery under that key (`RunSignedOnly … w.scheme w.key`). With `NoCollisionOn`
    over the step's input and `A`'s inputs, `⟨s.message, link ownCount a r p, a, next key⟩` is
    in `A`: the authorization the step accepted was made over `a`'s own nonce at that point, link
    `ownCount a r p` of the chain this run took (`runSteps_own_nonce_at`). So an authorization
    of `A` over a nonce that `a` never holds in this run is never the one an own-nonce step
    accepted: with 32-byte fields the step's input fixes the authorization (`Auth.input_inj`). -/
theorem runSteps_own_accepts_auth {init a : Bytes} {r : List SignerStep} {st st' : State}
    {v : VectorAcct} (hH : ∀ x, (C.hash x).length = 32) (h : runSteps C r st = .ok st')
    (hv : st.acct a = .vector v) (hn : v.nonce = C.hash init) {p : Nat} {s : SignerStep}
    (hp : r[p]? = some s) (hs : s.isOwn a = true) {t : State} {w : VectorAcct}
    (ht : runSteps C (r.take p) st = .ok t) (hw : t.acct a = .vector w) {A : List Auth}
    (hA : ∀ x ∈ A, x.message.length = 32 ∧ x.over.length = 32 ∧ x.addr.length = 32)
    (hlog : RunSignedOnly C r st w.scheme w.key (signedLog C (A.map Auth.input)))
    (hnc : NoCollisionOn C.hash ((s.message ++ w.nonce ++ a ++ s.entry.nextKey) ::
      A.map Auth.input))
    (hm : s.message.length = 32) (ha : a.length = 32) :
    (⟨s.message, nonceAt C.hash init a (ownMsg a r) (ownKey a r) (ownCount a r p), a,
      s.entry.nextKey⟩ : Auth) ∈ A := by
  obtain ⟨t₀, t₀', ht₀, hst⟩ := runSteps_ok_at h hp
  have := runSteps_det ht₀ ht
  subst this
  obtain ⟨hva, hno⟩ := SignerStep.isOwn_iff.mp hs
  have hv' : t₀.acct s.entry.vector = .vector w := by rw [hva]; exact hw
  have hl := hlog p s t₀ t₀' w hp ht₀ hst hv' rfl rfl
  rw [entryInput_own hno hv', hva] at hl
  obtain ⟨hwn', -⟩ := own_input_at hv hn hp hs ht₀ hw
  have hmem := own_step_signed_auth hst hno hv' (by rw [hva]; exact hl) (by rw [hva]; exact hnc)
    hA hm (by rw [hwn']; exact hH _) (by rw [hva]; exact ha)
  rw [hva, hwn'] at hmem
  exact hmem

/-- **Every step over a nonce account accepted one of its holder's authorizations, made over that
    account's nonce and the vector's own nonce at that point of the run** (run level, any
    authorizations). Take a run `r` that succeeds from a state holding a nonce account `n` at
    `na` with `n.nonce = C.hash init`, whose vector `n.vector` (32 bytes) holds `v`, SHA-256's
    32-byte outputs, and the step `s` at index `p` over `na`, with the state `t` before it holding
    `n'` at `na` and `w` at `s.entry.vector`. Let the holder of `w`'s key have signed the
    nonce-account authorizations `A`, any with 32-byte message, nonce-account nonce and address,
    and let the run have no forgery under that key. With `NoCollisionOn` over the step's outer and
    inner inputs and `A`'s, the authorization the step accepted is in `A` and was made over
    `na`'s nonce at that point (link `naCount na r p` of its chain), with the vector's own nonce
    at that point (`naVn`), for `n.vector`, with the step's message and next key. -/
theorem runSteps_na_accepts_auth {init na : Bytes} {r : List SignerStep} {st st' : State}
    {n : NonceAcct} {v : VectorAcct} (hH : ∀ x, (C.hash x).length = 32)
    (h : runSteps C r st = .ok st') (hn : st.acct na = .nonce n)
    (hv : st.acct n.vector = .vector v) (hN : n.nonce = C.hash init) {p : Nat} {s : SignerStep}
    (hp : r[p]? = some s) (hs : s.isOver na = true) {t : State} {n' : NonceAcct} {w : VectorAcct}
    (ht : runSteps C (r.take p) st = .ok t) (hn' : t.acct na = .nonce n')
    (hw : t.acct s.entry.vector = .vector w) {A : List NaAuth}
    (hA : ∀ x ∈ A, x.message.length = 32 ∧ x.naNonce.length = 32 ∧ x.addr.length = 32)
    (hlog : RunSignedOnly C r st w.scheme w.key (signedLog C (A.map (NaAuth.input C.hash))))
    (hnc : NoCollisionOn C.hash
      ((s.message ++ C.hash (n'.nonce ++ w.nonce) ++ s.entry.vector ++ s.entry.nextKey) ::
        (n'.nonce ++ w.nonce) :: (A.map (NaAuth.input C.hash) ++ A.map NaAuth.inner)))
    (hm : s.message.length = 32) (hva : n.vector.length = 32) :
    (⟨s.message,
      naNonceAt C.hash init n.vector (naMsg C.hash na n.vector v.nonce r)
        (naKey C.hash na n.vector v.nonce r) (naVn C.hash na n.vector v.nonce r) (naCount na r p),
      naVn C.hash na n.vector v.nonce r (naCount na r p), n.vector, s.entry.nextKey⟩ : NaAuth) ∈
      A := by
  obtain ⟨t₀, t₀', ht₀, hst⟩ := runSteps_ok_at h hp
  have := runSteps_det ht₀ ht
  subst this
  have hna := SignerStep.isOver_iff.mp hs
  have hl := hlog p s t₀ t₀' w hp ht₀ hst hw rfl rfl
  rw [entryInput_na hna hn' hw] at hl
  obtain ⟨hsv, hnn, hwn, -, -⟩ := na_input_at h hn hv hN hp hs ht₀ hn' hw
  have hmem := nonce_step_signed_pins hH hst hna hw hn' hl hnc hA hm
    (by rw [hnn]; exact hH _) (by rw [hsv]; exact hva)
  rw [hsv, hnn, hwn] at hmem
  exact hmem

/-- **Transaction 2 lands only right after transaction 1** (`Readme.md:249, 435`), run level.
    A holder pre-signs transaction 2, with message `m₂` and next key `k₂`, over the nonce
    `SHA256 y` that transaction 1, with step input `y`, would install. Take a run `r` that
    succeeds from a state holding a vector account `v` at `a` with `v.nonce = C.hash init`, the
    program's lengths, and an own-nonce step `s` at index `p` that hashed exactly transaction 2's
    input (`s.message ‖ w.nonce ‖ a ‖ next key = m₂ ‖ SHA256 y ‖ a ‖ k₂`, `w` the vector at `a`
    before it). With `NoCollisionOn` over `y` (signed by the holder, at least 96 bytes as every
    step input is) and `a`'s own-chain inputs in `r`, an earlier own-nonce step of `r`, at some
    index `q < p`, hashed exactly `y`: transaction 1 ran, in this run, before transaction 2. -/
theorem runSteps_presigned_after_first {init a : Bytes} {r : List SignerStep} {st st' : State}
    {v : VectorAcct} (hH : ∀ x, (C.hash x).length = 32) (hinit : init.length = 72)
    (ha : a.length = 32) (hm : ∀ s ∈ r, s.message.length = 32) (h : runSteps C r st = .ok st')
    (hv : st.acct a = .vector v) (hn : v.nonce = C.hash init) {p : Nat} {s : SignerStep}
    (hp : r[p]? = some s) (hs : s.isOwn a = true) {t : State} {w : VectorAcct}
    (ht : runSteps C (r.take p) st = .ok t) (hw : t.acct a = .vector w) {y m₂ k₂ : Bytes}
    (hy : 96 ≤ y.length) (hm₂ : m₂.length = 32)
    (hnc : NoCollisionOn C.hash (y :: ownInputs C.hash init a r))
    (hin : s.message ++ w.nonce ++ a ++ s.entry.nextKey = m₂ ++ C.hash y ++ a ++ k₂) :
    ∃ q s₁ t₁ w₁, q < p ∧ r[q]? = some s₁ ∧ s₁.isOwn a = true ∧
      runSteps C (r.take q) st = .ok t₁ ∧ t₁.acct a = .vector w₁ ∧
      s₁.message ++ w₁.nonce ++ a ++ s₁.entry.nextKey = y := by
  obtain ⟨hwn, -⟩ := own_input_at hv hn hp hs ht hw
  have hw32 : w.nonce.length = 32 := by rw [hwn]; exact hH _
  simp only [List.append_assoc] at hin
  obtain ⟨-, hin'⟩ := List.append_inj hin (by rw [hm s (List.mem_of_getElem? hp), hm₂])
  obtain ⟨hwy, -⟩ := List.append_inj hin' (by rw [hw32, hH])
  rw [hwn] at hwy
  obtain ⟨j', hj', hy'⟩ := presigned_chain_runs_in_order (ownShape hH hinit ha hm) hnc
    (ownCount_le a r p) hy hwy
  have hjlen : j' < (ownSteps a r).length := by have := ownCount_le a r p; omega
  obtain ⟨q, hq, hc⟩ := filter_index (SignerStep.isOwn a) r j' hjlen
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, (ownSteps a r)[j']? = some s₁ := ⟨_, List.getElem?_eq_getElem hjlen⟩
  have hrq : r[q]? = some s₁ := hq.trans hs₁
  have hown : s₁.isOwn a = true := (List.mem_filter.mp (List.mem_of_getElem? hs₁)).2
  have hcq : ownCount a r q = j' := hc
  have hqp : q < p := by
    refine Nat.lt_of_not_le fun hle => ?_
    have := ownCount_mono a r hle
    omega
  obtain ⟨t₁, ht₁⟩ := runSteps_take h q
  obtain ⟨w₁, hw₁, -⟩ := runSteps_own_nonce_at hv hn ht₁
  obtain ⟨-, hin₁⟩ := own_input_at hv hn hrq hown ht₁ hw₁
  refine ⟨q, s₁, t₁, w₁, hqp, hrq, hown, ht₁, hw₁, ?_⟩
  rw [hin₁, hcq, hy']

end Signed

/-! ## Cancel everything, run level -/

/-- Every nonce account in `st` holds a 32-byte nonce, as every nonce account the program creates
    or advances does: its nonce is always a SHA-256 output (`state.rs:181`,
    `advance.rs:126-128`). -/
def NonceLen32 (st : State) : Prop :=
  ∀ b n, st.acct b = .nonce n → n.nonce.length = 32

section Cancel

variable {C : Crypto}

theorem advanceEntry_NonceLen32 (hH : ∀ x, (C.hash x).length = 32) {m : Bytes} {slot : Nat}
    {st st' : State} {e : Entry} (h : advanceEntry C m slot st e = .ok st') (hi : NonceLen32 st) :
    NonceLen32 st' := by
  intro b n' hb
  by_cases hbv : b = e.vector
  · obtain ⟨v', hv'⟩ := advanceEntry_writes_vector h
    rw [← hbv, hb] at hv'
    cases hv'
  · by_cases hbna : e.nonceAcct = some b
    · obtain ⟨_, n, _, _, _, _, _, _, hst', _⟩ := advanceEntry_nonceAcct h hbna
      rw [hst'] at hb
      cases hb
      exact hH _
    · rw [advanceEntry_frame h hbv hbna] at hb
      exact hi b n' hb

/-- A successful run keeps every nonce account's nonce 32 bytes long. -/
theorem runSteps_NonceLen32 (hH : ∀ x, (C.hash x).length = 32) :
    ∀ {r : List SignerStep} {st st' : State}, runSteps C r st = .ok st' → NonceLen32 st →
      NonceLen32 st'
  | [], st, st', h, hi => by
    rw [runSteps_nil] at h
    subst h
    exact hi
  | s :: r, st, st', h, hi => by
    obtain ⟨s₁, h₁, h₂⟩ := runSteps_cons.mp h
    exact runSteps_NonceLen32 hH h₂ (advanceEntry_NonceLen32 hH h₁ hi)

/-- **Cancel everything** (`Readme.md:422`; `state.rs:151-153`; `advance.rs:35-37`), run level.
    Take a run `r` that succeeds from a state `st` holding a vector account `v` at `a` with
    `v.nonce = C.hash init`, in which every nonce account holds a 32-byte nonce, with the
    program's lengths (`ownShape`). Take an authorization of `a` made at link `i` of `a`'s chain
    in `r` (`i ≤ (ownSteps a r).length`; link `i` is `a`'s own nonce after any prefix of `r` with
    `i` own-nonce steps, `runSteps_own_nonce_at`), over `o` (`none`: the own nonce; `some x`: a
    nonce account whose nonce is the 32-byte `x`), with a 32-byte message `m` and next key `k`.
    Take any step `s` of `r` for `a` (at index `p`, over the own nonce or any nonce account) and
    the state `t` after the first `p` steps. The run succeeds, so `s` does, and
    `entryInput C.hash s.message t s.entry` is the bytes `s` hashed in `t`, whose hash `s` verified
    a signature over (`advanceEntry_signs_entryInput`). If the authorization's digest is that
    hash, with `NoCollisionOn` over the authorization's input, `s`'s input, their inner inputs,
    and `a`'s own-chain inputs in `r` (all hashed by the run, `mem_ownInputs`, or by the signer),
    then link `i` is the own nonce at `s` (`ownCount a r p = i`), `o` is what `s` is over
    (`naNonceIn t s.entry`), and the messages and next keys agree. -/
theorem runSteps_cancel_everything {init a : Bytes} {r : List SignerStep} {st st' : State}
    {v : VectorAcct} (hH : ∀ x, (C.hash x).length = 32) (hinit : init.length = 72)
    (ha : a.length = 32) (hm : ∀ s ∈ r, s.message.length = 32) (hN : NonceLen32 st)
    (_h : runSteps C r st = .ok st') (hv : st.acct a = .vector v) (hn : v.nonce = C.hash init)
    {p : Nat} {s : SignerStep} (hp : r[p]? = some s) (hsa : s.entry.vector = a)
    {t : State} (ht : runSteps C (r.take p) st = .ok t)
    {i : Nat} (hi : i ≤ (ownSteps a r).length) {o : Option Bytes}
    (ho : ∀ x, o = some x → x.length = 32) {m k : Bytes} (hm' : m.length = 32)
    (hnc : NoCollisionOn C.hash
      ([m ++ overNonce C.hash (nonceAt C.hash init a (ownMsg a r) (ownKey a r) i) o ++ a ++ k,
        entryInput C.hash s.message t s.entry] ++
       (o.toList.map (· ++ nonceAt C.hash init a (ownMsg a r) (ownKey a r) i) ++
        entryInner t s.entry) ++
       ownInputs C.hash init a r))
    (heq : C.hash (m ++ overNonce C.hash (nonceAt C.hash init a (ownMsg a r) (ownKey a r) i) o ++
        a ++ k) = C.hash (entryInput C.hash s.message t s.entry)) :
    ownCount a r p = i ∧ o = naNonceIn t s.entry ∧ m = s.message ∧ k = s.entry.nextKey := by
  obtain ⟨w, hw, hwn⟩ := runSteps_own_nonce_at hv hn ht
  have hown : ownNonceIn t a =
      nonceAt C.hash init a (ownMsg a r) (ownKey a r) (ownCount a r p) := by
    simp only [ownNonceIn, hw, hwn]
  have hlen' : ∀ x, naNonceIn t s.entry = some x → x.length = 32 := by
    intro x hx
    unfold naNonceIn at hx
    split at hx
    · cases hx
    · split at hx
      · rename_i n' hn'
        cases hx
        exact runSteps_NonceLen32 hH ht hN _ _ hn'
      · cases hx
  have hin : entryInput C.hash s.message t s.entry = s.message ++
      overNonce C.hash (nonceAt C.hash init a (ownMsg a r) (ownKey a r) (ownCount a r p))
        (naNonceIn t s.entry) ++ a ++ s.entry.nextKey := by
    simp only [entryInput, hsa, hown]
  have hinner : entryInner t s.entry = (naNonceIn t s.entry).toList.map
      (· ++ nonceAt C.hash init a (ownMsg a r) (ownKey a r) (ownCount a r p)) := by
    simp only [entryInner, hsa, hown]
  rw [hin, hinner] at hnc
  rw [hin] at heq
  obtain ⟨hij, hoo, hmm, hkk⟩ := cancel_everything (ownShape hH hinit ha hm) hi
    (ownCount_le a r p) hm' (hm s (List.mem_of_getElem? hp)) ho hlen' hnc heq
  exact ⟨hij.symm, hoo, hmm, hkk⟩

/-- **Moving the own nonce cancels everything outstanding** (`Readme.md:422`), run level. Under
    `runSteps_cancel_everything`'s hypotheses (the run `r` succeeds), let the authorization be
    made over the own nonce that `a` held after the first `q` steps of `r` (`wq.nonce`, `wq` the
    vector account at `a` in that state): its input is `m ‖ overNonce wq.nonce o ‖ a ‖ k`. If some
    step at index `j` with `q ≤ j < p` is over `a`'s own nonce, then its digest is not the hash of
    the bytes the step `s` at `p` hashes (`entryInput`): once the own nonce has moved, no later
    step for `a`, over the own nonce or over any of `a`'s nonce accounts, signs over that
    authorization's digest. -/
theorem runSteps_cancelled {init a : Bytes} {r : List SignerStep} {st st' : State}
    {v : VectorAcct} (hH : ∀ x, (C.hash x).length = 32) (hinit : init.length = 72)
    (ha : a.length = 32) (hm : ∀ s ∈ r, s.message.length = 32) (hN : NonceLen32 st)
    (h : runSteps C r st = .ok st') (hv : st.acct a = .vector v) (hn : v.nonce = C.hash init)
    {q : Nat} {sq : State} {wq : VectorAcct} (hq : runSteps C (r.take q) st = .ok sq)
    (hwq : sq.acct a = .vector wq)
    {j : Nat} {s' : SignerStep} (hj : r[j]? = some s') (hs' : s'.isOwn a = true)
    {p : Nat} (hqj : q ≤ j) (hjp : j < p)
    {s : SignerStep} (hp : r[p]? = some s) (hsa : s.entry.vector = a)
    {t : State} (ht : runSteps C (r.take p) st = .ok t)
    {o : Option Bytes} (ho : ∀ x, o = some x → x.length = 32) {m k : Bytes} (hm' : m.length = 32)
    (hnc : NoCollisionOn C.hash
      ([m ++ overNonce C.hash wq.nonce o ++ a ++ k, entryInput C.hash s.message t s.entry] ++
       (o.toList.map (· ++ wq.nonce) ++ entryInner t s.entry) ++ ownInputs C.hash init a r)) :
    C.hash (m ++ overNonce C.hash wq.nonce o ++ a ++ k) ≠
      C.hash (entryInput C.hash s.message t s.entry) := by
  intro heq
  obtain ⟨wq', hwq', hwqn⟩ := runSteps_own_nonce_at hv hn hq
  rw [hwq] at hwq'
  cases hwq'
  rw [hwqn] at hnc heq
  obtain ⟨hc, -⟩ := runSteps_cancel_everything hH hinit ha hm hN h hv hn hp hsa ht
    (ownCount_le a r q) ho hm' hnc heq
  have h₁ := ownCount_mono a r hqj
  have h₂ := ownCount_succ_of_own hj hs'
  have h₃ := ownCount_mono a r (show j + 1 ≤ p by omega)
  omega

/-- One step keeps a fixed-key vector's scheme and key (`fixed_key_never_changes`). -/
theorem advanceEntry_keeps_key {s : SignerStep} {st st' : State} {a : Bytes} {v : VectorAcct}
    (h : advanceEntry C s.message s.slot st s.entry = .ok st') (hv : st.acct a = .vector v)
    (hr : v.scheme.rotates = false) :
    ∃ v', st'.acct a = .vector v' ∧ v'.scheme = v.scheme ∧ v'.key = v.key := by
  by_cases hva : s.entry.vector = a
  · subst hva
    obtain ⟨_, v'', nonce, hsa, hst'⟩ := advanceEntry_step h hv
    have := fixed_key_never_changes hr hsa
    subst this
    exact ⟨_, hst', rfl, rfl⟩
  · have hna : s.entry.nonceAcct ≠ some a := by
      intro hna
      obtain ⟨_, n, _, _, hn, _⟩ := advanceEntry_nonceAcct h hna
      rw [hv] at hn
      cases hn
    refine ⟨v, ?_, rfl, rfl⟩
    rw [advanceEntry_frame h (fun h' => hva h'.symm) hna]
    exact hv

/-- **A fixed-key vector keeps its key along a run.** If a run succeeds from a state holding a
    vector account `v` at `a` whose scheme does not rotate (Ed25519, EIP-191, secp256k1,
    Falcon-512, ML-DSA-44), its final state holds at `a` a vector account with `v`'s scheme and
    key. Applied to each prefix, every step for such a vector runs under its starting scheme and
    key, so one `RunSignedOnly` for that key covers all of them. -/
theorem runSteps_keeps_key {a : Bytes} : ∀ {r : List SignerStep} {st st' : State} {v : VectorAcct},
    runSteps C r st = .ok st' → st.acct a = .vector v → v.scheme.rotates = false →
      ∃ v', st'.acct a = .vector v' ∧ v'.scheme = v.scheme ∧ v'.key = v.key
  | [], st, st', v, h, hv, _ => by
    rw [runSteps_nil] at h
    subst h
    exact ⟨v, hv, rfl, rfl⟩
  | s :: r, st, st', v, h, hv, hr => by
    obtain ⟨s₁, h₁, h₂⟩ := runSteps_cons.mp h
    obtain ⟨v₁, hv₁, hs₁, hk₁⟩ := advanceEntry_keeps_key h₁ hv hr
    obtain ⟨v', hv', hs', hk'⟩ := runSteps_keeps_key h₂ hv₁ (by rw [hs₁]; exact hr)
    exact ⟨v', hv', hs'.trans hs₁, hk'.trans hk₁⟩

/-- An authorization of the vector at `a` as its signer makes it relative to `a`'s chain in a
    run: at link `link` of the chain, over `over` (`none`: the own nonce; `some x`: a nonce
    account whose nonce is `x`), with a message and a next key. -/
structure ChainAuth where
  link : Nat
  over : Option Bytes
  message : Bytes
  nextKey : Bytes

/-- The outer bytes a `ChainAuth`'s digest hashes:
    `message ‖ overNonce (link link of a's chain) over ‖ a ‖ next key`. -/
def ChainAuth.input (H : Bytes → Bytes) (init a : Bytes) (r : List SignerStep) (x : ChainAuth) :
    Bytes :=
  x.message ++ overNonce H (nonceAt H init a (ownMsg a r) (ownKey a r) x.link) x.over ++ a ++
    x.nextKey

/-- The inner bytes it hashes over a nonce account: `x ‖ link`, when `over = some x`. -/
def ChainAuth.inner (H : Bytes → Bytes) (init a : Bytes) (r : List SignerStep) (x : ChainAuth) :
    List Bytes :=
  x.over.toList.map (· ++ nonceAt H init a (ownMsg a r) (ownKey a r) x.link)

/-- **Among authorizations made on this run's chain, a step for `a` accepted one made at the
    current link** (no forgery plus cancel-everything, run level). Take a run `r` that succeeds
    from a state `st` holding a vector account `v` at `a` with `v.nonce = C.hash init`, every
    nonce account holding a 32-byte nonce, and the program's lengths. Let `w` be the vector
    account at `a` in the state `t` before the step `s` at index `p`, a step for `a`. Let the
    holder of `w`'s key have signed the authorizations `A`, **each made at a link of the chain `a`
    takes in this run** (`ChainAuth.input` builds its nonce from `nonceAt` of the run's own
    messages and next keys), with 32-byte message and nonce-account nonce, and let the run have no
    forgery under that key (`RunSignedOnly … w.scheme w.key`). With `NoCollisionOn` over the
    step's input and inner input, the authorizations' inputs and inner inputs, and `a`'s
    own-chain inputs, `s` hashed exactly the input of some `x ∈ A` (`entryInput`, the bytes whose
    hash `s` verified a signature over), and that `x` was made at the current link
    (`x.link = ownCount a r p`), over what `s` is over (`naNonceIn t s.entry`), with `s`'s message
    and next key.

    Scope: the hypothesis that every logged authorization is on this run's chain excludes a
    holder who also signed over a nonce the run never reaches (a pre-signed branch cut off by an
    inert `Advance`, `Readme.md:429-435`; an earlier life of the address). For those, use
    `runSteps_own_accepts_auth` and `runSteps_na_accepts_auth`, which take any authorizations. -/
theorem runSteps_accepts_current_auth {init a : Bytes} {r : List SignerStep} {st st' : State}
    {v : VectorAcct} (hH : ∀ x, (C.hash x).length = 32) (hinit : init.length = 72)
    (ha : a.length = 32) (hm : ∀ s ∈ r, s.message.length = 32) (hN : NonceLen32 st)
    (h : runSteps C r st = .ok st') (hv : st.acct a = .vector v) (hn : v.nonce = C.hash init)
    {p : Nat} {s : SignerStep} (hp : r[p]? = some s) (hsa : s.entry.vector = a)
    {t : State} {w : VectorAcct} (ht : runSteps C (r.take p) st = .ok t)
    (hw : t.acct a = .vector w) {A : List ChainAuth}
    (hA : ∀ x ∈ A, x.link ≤ (ownSteps a r).length ∧ (∀ y, x.over = some y → y.length = 32) ∧
      x.message.length = 32)
    (hlog : RunSignedOnly C r st w.scheme w.key
      (signedLog C (A.map (ChainAuth.input C.hash init a r))))
    (hnc : NoCollisionOn C.hash
      (entryInput C.hash s.message t s.entry :: entryInner t s.entry ++
        A.map (ChainAuth.input C.hash init a r) ++ A.flatMap (ChainAuth.inner C.hash init a r) ++
        ownInputs C.hash init a r)) :
    ∃ x ∈ A, ChainAuth.input C.hash init a r x = entryInput C.hash s.message t s.entry ∧
      x.link = ownCount a r p ∧ x.over = naNonceIn t s.entry ∧ x.message = s.message ∧
      x.nextKey = s.entry.nextKey := by
  obtain ⟨t₀, t₀', ht₀, hst⟩ := runSteps_ok_at h hp
  have := runSteps_det ht₀ ht
  subst this
  have hl := hlog p s t₀ t₀' w hp ht₀ hst (by rw [hsa]; exact hw) rfl rfl
  have hmem := signed_input_mem hl (hnc.mono fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hx))))
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hmem
  obtain ⟨hxl, hxo, hxm⟩ := hA x hx
  have hnc' : NoCollisionOn C.hash
      ([x.message ++ overNonce C.hash (nonceAt C.hash init a (ownMsg a r) (ownKey a r) x.link)
          x.over ++ a ++ x.nextKey, entryInput C.hash s.message t₀ s.entry] ++
       (x.over.toList.map (· ++ nonceAt C.hash init a (ownMsg a r) (ownKey a r) x.link) ++
        entryInner t₀ s.entry) ++ ownInputs C.hash init a r) := by
    refine hnc.mono fun y hy => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with ((rfl | rfl) | (hy | hy)) | hy
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map_of_mem hx))))
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨x, hx, hy⟩)))
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ hy)))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hy)
  obtain ⟨hc, ho, hmm, hkk⟩ := runSteps_cancel_everything hH hinit ha hm hN h hv hn hp hsa ht₀
    hxl hxo hxm hnc' (congrArg C.hash hxe)
  exact ⟨x, hx, hxe, hc.symm, ho, hmm, hkk⟩

end Cancel

/-! ## XMSS leaves along a run -/

section Xmss

variable {C : Crypto}

/-- The state after the first `k + 1` steps is the state after the first `k` and step `k`. -/
theorem runSteps_take_succ {r : List SignerStep} {st t t' : State} {k : Nat} {s : SignerStep}
    (hk : r[k]? = some s) (ht : runSteps C (r.take k) st = .ok t)
    (hs : advanceEntry C s.message s.slot t s.entry = .ok t') :
    runSteps C (r.take (k + 1)) st = .ok t' := by
  rw [List.take_add_one, hk, Option.toList_some]
  exact runSteps_append.mpr ⟨t, ht, runSteps_cons.mpr ⟨t', hs, runSteps_nil.mpr rfl⟩⟩

/-- **One step and an XMSS vector's leaf counter.** A step that succeeds from a state holding an
    XMSS vector account `v` at `a` leaves an XMSS vector account `v'` there. If the step is for
    `a`, it signed at a leaf at or above `v.nextLeaf`, and if it kept the key, `v'.nextLeaf` is
    just past that leaf (`schemes/xmss.rs:39-56`). If it is for another vector, `v' = v`. -/
theorem advanceEntry_xmss_step {s : SignerStep} {st st' : State} {a : Bytes} {v : VectorAcct}
    (h : advanceEntry C s.message s.slot st s.entry = .ok st') (hv : st.acct a = .vector v)
    (hx : v.scheme = .xmss) :
    ∃ v', st'.acct a = .vector v' ∧ v'.scheme = .xmss ∧
      (s.entry.vector = a → v.nextLeaf ≤ C.leaf s.entry.sig ∧
        (v'.key = v.key → v'.nextLeaf = C.leaf s.entry.sig + 1)) ∧
      (s.entry.vector ≠ a → v' = v) := by
  by_cases hva : s.entry.vector = a
  · subst hva
    obtain ⟨_, w, nonce, hsa, hst'⟩ := advanceEntry_step h hv
    refine ⟨{ w with nonce := nonce }, hst', (schemeAdvance_frame hsa).1.trans hx,
      fun _ => ⟨xmss_leaf_ge_nextLeaf hx hsa, fun hk => ?_⟩, fun hne => absurd rfl hne⟩
    exact (xmss_keep_moves_leaf_forward hx hsa hk).2.1
  · have hna : s.entry.nonceAcct ≠ some a := by
      intro hna
      obtain ⟨_, n, _, _, hn, _⟩ := advanceEntry_nonceAcct h hna
      rw [hv] at hn
      cases hn
    refine ⟨v, ?_, hx, fun h' => absurd h' hva, fun _ => rfl⟩
    rw [advanceEntry_frame h (fun h' => hva h'.symm) hna]
    exact hv

/-- **XMSS: under a kept key, the leaves a run signs at strictly increase** (run level,
    `schemes/xmss.rs:16-18`). Take a run `r` that succeeds from `st`, two steps `sᵢ`, `sⱼ` at
    indices `i < j`, both for the vector `a`, which is an XMSS account `vᵢ` in the state before
    `sᵢ`. If no step from `i` to `j - 1` changes `a`'s key (stated on the run's own states), then
    `sⱼ` signed at a higher leaf than `sᵢ`. Steps for other vectors in between do not matter. A
    rotation in between is excluded by the hypothesis, and it is needed: rotating away and back
    reopens the leaves (`Theorems.lean`'s `Examples`, `Readme.md:125`). -/
theorem runSteps_xmss_leaves_increase {r : List SignerStep} {st st' : State} {a : Bytes}
    (h : runSteps C r st = .ok st') {i j : Nat} (hij : i < j) {sᵢ sⱼ : SignerStep}
    (hi : r[i]? = some sᵢ) (hj : r[j]? = some sⱼ) (hai : sᵢ.entry.vector = a)
    (haj : sⱼ.entry.vector = a) {tᵢ : State} {vᵢ : VectorAcct}
    (hti : runSteps C (r.take i) st = .ok tᵢ) (hvi : tᵢ.acct a = .vector vᵢ)
    (hx : vᵢ.scheme = .xmss)
    (hkeep : ∀ k, i ≤ k → k < j → ∀ t t' u u', runSteps C (r.take k) st = .ok t →
      runSteps C (r.take (k + 1)) st = .ok t' → t.acct a = .vector u →
      t'.acct a = .vector u' → u'.key = u.key) :
    C.leaf sᵢ.entry.sig < C.leaf sⱼ.entry.sig := by
  -- After step `i`, and after every later step before `j`, `a` is an XMSS account whose counter
  -- is past `sᵢ`'s leaf.
  have key : ∀ d, i + 1 + d ≤ j → ∃ t u, runSteps C (r.take (i + 1 + d)) st = .ok t ∧
      t.acct a = .vector u ∧ u.scheme = .xmss ∧ C.leaf sᵢ.entry.sig + 1 ≤ u.nextLeaf := by
    intro d
    induction d with
    | zero =>
      intro _
      obtain ⟨t₀, t₁, ht₀, hs⟩ := runSteps_ok_at h hi
      have := runSteps_det ht₀ hti
      subst this
      have ht₁ := runSteps_take_succ hi ht₀ hs
      obtain ⟨u, hu, hux, hfor, -⟩ := advanceEntry_xmss_step hs hvi hx
      have hk := hkeep i (Nat.le_refl _) hij _ _ _ _ ht₀ ht₁ hvi hu
      exact ⟨t₁, u, ht₁, hu, hux, by rw [(hfor hai).2 hk]; exact Nat.le_refl _⟩
    | succ d ih =>
      intro hd
      obtain ⟨t, u, ht, hu, hux, hlt⟩ := ih (by omega)
      have hk : i + 1 + d < r.length := by
        have := (List.getElem?_eq_some_iff.mp hj).1
        omega
      obtain ⟨s, hs⟩ : ∃ s, r[i + 1 + d]? = some s := ⟨_, List.getElem?_eq_getElem hk⟩
      obtain ⟨t₀, t₁, ht₀, hst⟩ := runSteps_ok_at h hs
      have := runSteps_det ht₀ ht
      subst this
      have ht₁ := runSteps_take_succ hs ht₀ hst
      obtain ⟨u', hu', hux', hfor, hother⟩ := advanceEntry_xmss_step hst hu hux
      refine ⟨t₁, u', by rw [show i + 1 + (d + 1) = i + 1 + d + 1 by omega]; exact ht₁, hu', hux',
        ?_⟩
      by_cases hsa : s.entry.vector = a
      · have hkk := hkeep (i + 1 + d) (by omega) (by omega) _ _ _ _ ht₀ ht₁ hu hu'
        obtain ⟨hge, hnl⟩ := hfor hsa
        rw [hnl hkk]
        omega
      · rw [hother hsa]
        exact hlt
  obtain ⟨t, u, ht, hu, hux, hlt⟩ := key (j - (i + 1)) (by omega)
  rw [show i + 1 + (j - (i + 1)) = j by omega] at ht
  obtain ⟨t₀, t₁, ht₀, hst⟩ := runSteps_ok_at h hj
  have := runSteps_det ht₀ ht
  subst this
  obtain ⟨_, -, -, hfor, -⟩ := advanceEntry_xmss_step hst hu hux
  have := (hfor haj).1
  omega

end Xmss

/-! ## Examples

Concrete runs with a stand-in hash and stand-in verifiers. On the first two, every hypothesis of
`runSteps_own_no_replay` and of `runSteps_na_no_replay` holds. The last ones use a verifier that
accepts a signature over every message, so it is an `IdealVerifier` for no log, and show that
`RunSignedOnly` and every other hypothesis of `runSteps_own_accepts_auth` and
`runSteps_accepts_current_auth` hold together on a run, with a log that also holds an orphaned
pre-signed branch. They are about which runs and hypotheses can occur together, not about
cryptography. -/

namespace BridgeExamples

/-- A stand-in for SHA-256: the input's length as one byte, then its first 31 bytes, zero-padded.
    It outputs 32 bytes, and has no collision among the inputs of the runs below. -/
private def tagHash (x : Bytes) : Bytes := x.length.toUInt8 :: (x ++ List.replicate 31 0).take 31

/-- Every signature verifies: these examples are not about signatures. -/
private def toyC : Crypto := ⟨tagHash, fun _ _ _ _ => true, fun _ => 0⟩

private theorem toyC_hash32 (x : Bytes) : (toyC.hash x).length = 32 := by
  simp [toyC, tagHash]

private def vecA : Bytes := List.replicate 32 1
private def naA : Bytes := List.replicate 32 5
private def initA : Bytes := List.replicate 72 2
private def initN : Bytes := naGenesis naA (List.replicate 40 6)
private def m₁ : Bytes := List.replicate 32 3
private def m₂ : Bytes := List.replicate 32 4

/-- An Ed25519 vector at `vecA` at the head of its chain, and a nonce account `naA` of it
    created in slot 0, at the head of its own. -/
private def stA : State :=
  ⟨fun b => if b = vecA then .vector ⟨.ed25519, tagHash initA, [], 0, 0⟩
    else if b = naA then .nonce ⟨tagHash initN, vecA, 0⟩ else .other⟩

/-- Two steps of `vecA` over its own nonce, in slot 1. -/
private def ownRun : List SignerStep :=
  [⟨m₁, 1, ⟨vecA, none, [], []⟩⟩, ⟨m₂, 1, ⟨vecA, none, [], []⟩⟩]

/-- Two steps of `vecA` over its nonce account `naA`, in slot 1. -/
private def naRun : List SignerStep :=
  [⟨m₁, 1, ⟨vecA, some naA, [], []⟩⟩, ⟨m₂, 1, ⟨vecA, some naA, [], []⟩⟩]

private theorem ok_of_isOk {x : Except Err State} (h : x.isOk = true) : ∃ y, x = .ok y := by
  cases x with
  | error e => cases h
  | ok y => exact ⟨y, rfl⟩

private theorem hvA : stA.acct vecA = .vector ⟨.ed25519, tagHash initA, [], 0, 0⟩ := rfl
private theorem hnA : stA.acct naA = .nonce ⟨tagHash initN, vecA, 0⟩ := rfl

/-- Both runs succeed, each with two steps on its chain. -/
example : (runSteps toyC ownRun stA).isOk = true ∧ (ownSteps vecA ownRun).length = 2 ∧
    (runSteps toyC naRun stA).isOk = true ∧
    (naSteps toyC.hash naA vecA (tagHash initA) naRun).length = 2 := by
  decide

/-- `runSteps_own_no_replay` on `ownRun`: its two own-nonce steps verify signatures over
    different bytes. -/
example : ∃ t w, runSteps toyC (ownRun.take 1) stA = .ok t ∧ t.acct vecA = .vector w ∧
    signed (digestOf toyC m₁ (tagHash initA) vecA []) ≠
      signed (digestOf toyC m₂ w.nonce vecA []) := by
  obtain ⟨st', h⟩ := ok_of_isOk (show (runSteps toyC ownRun stA).isOk = true by decide)
  obtain ⟨t, ht⟩ := runSteps_take h 1
  obtain ⟨w, hw, -⟩ := runSteps_own_nonce ht hvA
  refine ⟨t, w, ht, hw, ?_⟩
  exact runSteps_own_no_replay (r := ownRun) (p := 0) (q := 1)
    (s₁ := ⟨m₁, 1, ⟨vecA, none, [], []⟩⟩) (s₂ := ⟨m₂, 1, ⟨vecA, none, [], []⟩⟩)
    (t₁ := stA) (w₁ := ⟨.ed25519, tagHash initA, [], 0, 0⟩) (t₂ := t) (w₂ := w)
    toyC_hash32 (by decide) (by decide) (by decide) h hvA rfl (by unfold NoCollisionOn; decide)
    (by decide) rfl rfl rfl rfl rfl hvA ht hw

/-- `runSteps_na_no_replay` on `naRun`: its two steps over `naA` verify signatures over
    different bytes. (`initN` is built with `naGenesis`, whose `"nonce"` tag the kernel reduces:
    `decide +kernel`.) -/
example : ∃ t n w, runSteps toyC (naRun.take 1) stA = .ok t ∧ t.acct naA = .nonce n ∧
    t.acct vecA = .vector w ∧
    signed (digestOf toyC m₁ (signedNonce toyC (tagHash initN) (tagHash initA)) vecA []) ≠
      signed (digestOf toyC m₂ (signedNonce toyC n.nonce w.nonce) vecA []) := by
  obtain ⟨st', h⟩ := ok_of_isOk (show (runSteps toyC naRun stA).isOk = true by decide)
  obtain ⟨t, ht⟩ := runSteps_take h 1
  obtain ⟨n, hn, -, -⟩ := runSteps_na_nonce ht hnA hvA
  obtain ⟨w, hw, -⟩ := runSteps_own_nonce ht hvA
  refine ⟨t, n, w, ht, hn, hw, ?_⟩
  exact runSteps_na_no_replay (r := naRun) (p := 0) (q := 1)
    (s₁ := ⟨m₁, 1, ⟨vecA, some naA, [], []⟩⟩) (s₂ := ⟨m₂, 1, ⟨vecA, some naA, [], []⟩⟩)
    (t₁ := stA) (n₁ := ⟨tagHash initN, vecA, 0⟩) (w₁ := ⟨.ed25519, tagHash initA, [], 0, 0⟩)
    (t₂ := t) (n₂ := n) (w₂ := w)
    toyC_hash32 (by decide +kernel) (by decide) (by decide) h hnA hvA rfl
    (by unfold NoCollisionOn; decide +kernel) (by decide) rfl rfl rfl rfl rfl hnA hvA ht hn hw

/-- A complete stand-in verifier: for every key and message it accepts exactly one signature,
    `tagHash (key ‖ message)`. Every message has a signature, so no log makes it an
    `IdealVerifier`. -/
private def keyedC : Crypto :=
  ⟨tagHash, fun _ k msg sig => decide (sig = tagHash (k ++ msg)), fun _ => 0⟩

private theorem keyedC_hash32 (x : Bytes) : (keyedC.hash x).length = 32 := by
  simp [keyedC, tagHash]

/-- `keyedC` is an `IdealVerifier` for no key and no log (`not_idealVerifier_of_complete`). -/
example (k : Bytes) (log : List Bytes) : ¬ IdealVerifier keyedC .ed25519 k log :=
  not_idealVerifier_of_complete (fun d => ⟨tagHash (k ++ signed d), by simp [keyedC]⟩) log

private def n₀ : Bytes := tagHash initA
private def n₁ : Bytes := tagHash (m₁ ++ n₀ ++ vecA ++ [])
private def m₃ : Bytes := List.replicate 32 5
private def m₄ : Bytes := List.replicate 32 6

/-- The holder's two signatures, each over the digest of its step (key `[]`). -/
private def sig₁ : Bytes := tagHash ([] ++ signed (tagHash (m₁ ++ n₀ ++ vecA ++ [])))
private def sig₂ : Bytes := tagHash ([] ++ signed (tagHash (m₂ ++ n₁ ++ vecA ++ [])))

/-- An Ed25519 vector at `vecA` with key `[]`, at the head of its chain, and nothing else. -/
private def stK : State :=
  ⟨fun b => if b = vecA then .vector ⟨.ed25519, n₀, [], 0, 0⟩ else .other⟩

private theorem hvK : stK.acct vecA = .vector ⟨.ed25519, n₀, [], 0, 0⟩ := rfl

/-- Two own-nonce steps of `vecA`, in slot 1, signed by the holder. -/
private def signedRun : List SignerStep :=
  [⟨m₁, 1, ⟨vecA, none, [], sig₁⟩⟩, ⟨m₂, 1, ⟨vecA, none, [], sig₂⟩⟩]

/-- What the holder signed: the two authorizations the run uses; one over the first nonce with
    another message, a branch the run did not take; and one pre-signed over the nonce that branch
    would have installed, which `vecA` never holds in this run. -/
private def auths : List Auth :=
  [⟨m₁, n₀, vecA, []⟩, ⟨m₂, n₁, vecA, []⟩, ⟨m₃, n₀, vecA, []⟩,
    ⟨m₄, tagHash (m₃ ++ n₀ ++ vecA ++ []), vecA, []⟩]

/-- The same holder's authorizations on this run's chain, as `ChainAuth`s. -/
private def chainAuths : List ChainAuth :=
  [⟨0, none, m₁, []⟩, ⟨1, none, m₂, []⟩, ⟨0, none, m₃, []⟩]

/-- `signedRun` succeeds. (`signed` holds the `"vector:"` tag, which the kernel reduces:
    `decide +kernel`.) -/
private theorem signedRun_ok : (runSteps keyedC signedRun stK).isOk = true := by decide +kernel

/-- The two inputs `signedRun`'s steps hash. -/
private theorem signedRun_inputs {p : Nat} {sp : SignerStep} {t t' : State} {w : VectorAcct}
    (hp : signedRun[p]? = some sp) (ht : runSteps keyedC (signedRun.take p) stK = .ok t)
    (_hst : advanceEntry keyedC sp.message sp.slot t sp.entry = .ok t')
    (hw : t.acct sp.entry.vector = .vector w) :
    entryInput keyedC.hash sp.message t sp.entry = m₁ ++ n₀ ++ vecA ++ [] ∨
      entryInput keyedC.hash sp.message t sp.entry = m₂ ++ n₁ ++ vecA ++ [] := by
  match p, hp with
  | 0, hp =>
    obtain rfl : sp = ⟨m₁, 1, ⟨vecA, none, [], sig₁⟩⟩ := (Option.some.inj hp).symm
    obtain ⟨w', hw', hwn⟩ := runSteps_own_nonce ht hvK
    have hw'' : t.acct vecA = .vector w := hw
    rw [hw''] at hw'
    cases hw'
    left
    rw [entryInput_own rfl hw'', hwn]
    decide
  | 1, hp =>
    obtain rfl : sp = ⟨m₂, 1, ⟨vecA, none, [], sig₂⟩⟩ := (Option.some.inj hp).symm
    obtain ⟨w', hw', hwn⟩ := runSteps_own_nonce ht hvK
    have hw'' : t.acct vecA = .vector w := hw
    rw [hw''] at hw'
    cases hw'
    right
    rw [entryInput_own rfl hw'', hwn]
    decide
  | _ + 2, hp => simp [signedRun] at hp

/-- `RunSignedOnly` holds on `signedRun` for the log `auths`, though `keyedC` accepts signatures
    over every message. -/
private theorem signedRun_signedOnly : RunSignedOnly keyedC signedRun stK .ed25519 []
    (signedLog keyedC (auths.map Auth.input)) := by
  intro p sp t t' w hp ht hst hw _ _
  rcases signedRun_inputs hp ht hst hw with h | h <;> rw [h] <;> decide +kernel

/-- …and for the log `chainAuths`. -/
private theorem signedRun_chainSignedOnly : RunSignedOnly keyedC signedRun stK .ed25519 []
    (signedLog keyedC (chainAuths.map (ChainAuth.input keyedC.hash initA vecA signedRun))) := by
  intro p sp t t' w hp ht hst hw _ _
  rcases signedRun_inputs hp ht hst hw with h | h <;> rw [h] <;> decide +kernel

/-- `runSteps_own_accepts_auth` on `signedRun`, at its second step, with the complete verifier
    `keyedC` and the log `auths`, which also holds an orphaned branch: every hypothesis holds. -/
example : (⟨m₂, nonceAt keyedC.hash initA vecA (ownMsg vecA signedRun) (ownKey vecA signedRun)
    (ownCount vecA signedRun 1), vecA, []⟩ : Auth) ∈ auths := by
  obtain ⟨st', h⟩ := ok_of_isOk signedRun_ok
  obtain ⟨t, ht⟩ := runSteps_take h 1
  obtain ⟨w, hw, hwn⟩ := runSteps_own_nonce ht hvK
  obtain ⟨w', hw', hs, hk⟩ := runSteps_keeps_key ht hvK rfl
  rw [hw] at hw'
  cases hw'
  exact runSteps_own_accepts_auth (init := initA) (p := 1) (s := ⟨m₂, 1, ⟨vecA, none, [], sig₂⟩⟩)
    keyedC_hash32 h hvK rfl rfl rfl ht hw (by decide) (by rw [hs, hk]; exact signedRun_signedOnly)
    (by rw [hwn]; unfold NoCollisionOn; decide) (by decide) (by decide)

/-- `runSteps_accepts_current_auth` on `signedRun`, at its second step, with `keyedC` and the
    log `chainAuths`: every hypothesis holds, and the authorization it names was made at link 1,
    the current one. -/
example : ∃ x ∈ chainAuths, x.link = 1 ∧ x.message = m₂ := by
  obtain ⟨st', h⟩ := ok_of_isOk signedRun_ok
  obtain ⟨t, ht⟩ := runSteps_take h 1
  obtain ⟨w, hw, hwn⟩ := runSteps_own_nonce ht hvK
  obtain ⟨w', hw', hs, hk⟩ := runSteps_keeps_key ht hvK rfl
  rw [hw] at hw'
  cases hw'
  have hNL : NonceLen32 stK := by
    intro b n hb
    simp only [stK] at hb
    split at hb <;> cases hb
  have hent : entryInput keyedC.hash m₂ t ⟨vecA, none, [], sig₂⟩ =
      m₂ ++ ownNonceAfter keyedC.hash vecA n₀ (signedRun.take 1) ++ vecA ++ [] := by
    rw [entryInput_own rfl hw, hwn]
  obtain ⟨x, hx, -, hl, -, hxm, -⟩ := runSteps_accepts_current_auth (init := initA) (p := 1)
    (s := ⟨m₂, 1, ⟨vecA, none, [], sig₂⟩⟩) (A := chainAuths) keyedC_hash32 (by decide)
    (by decide) (by decide) hNL h hvK rfl rfl rfl ht hw (by decide)
    (by rw [hs, hk]; exact signedRun_chainSignedOnly)
    (by
      rw [hent]
      simp only [entryInner, naNonceIn, Option.toList_none, List.map_nil]
      unfold NoCollisionOn
      decide)
  exact ⟨x, hx, by rw [hl]; decide, hxm⟩

end BridgeExamples

end VectorModel

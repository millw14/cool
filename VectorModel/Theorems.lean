/-
  VectorModel.Theorems: what `Advance` and `Passthrough` guarantee, proven about the model in
  `VectorModel/Model.lean`. How far a result carries over to the program is what that file's
  header discusses. Three things to keep in mind throughout: `message` is a free parameter
  (`VectorModel/Binding.lean` computes it from the transaction's bytes), "verified" means
  `Crypto.verify` returned `true` (no unforgeability is assumed; `VectorModel/Bridge.lean`
  assumes, as a hypothesis about a run, that its verifications are no forgeries), and the
  account lifecycle is not modelled there
  (`VectorModel/Lifecycle.lean` models it).

  * One scheme step (`schemeAdvance`): it verified the signature under the current key;
    fixed-key schemes keep their key; consecutive Winternitz keys differ; while XMSS keeps
    its key, the counter moves past the leaf that signed.
  * One signer (`advanceEntry`): what it verified and wrote, and that it touches no account
    but its vector and its nonce account (`advanceEntry_frame`).
  * A whole `Advance`: `advance_signed_by_current_key` describes, against the state the
    `Advance` started from, the signature of each listed account's first entry.
  * `NonceAcctsFixedKey`: no nonce account belongs to a Winternitz or XMSS vector. `Advance`
    and whole transactions preserve it, and under it those vectors always sign over their
    own nonce.
  * Transactions: the state before each instruction (`execFrom_ok_at`); every instruction
    before the first `Advance` of a committed transaction is `.other`, so that `Advance`
    starts from the transaction's starting state (`execTx_before_first_advance`); and
    `passthrough_requires_signature`.
  * `Examples`: runs in which, in the model as in the program, a one-time key signs a second
    time, Winternitz A → B → A and XMSS rotating back to an old key (`Readme.md:125`); and a
    check that the conclusion of `passthrough_requires_signature`, unlike an earlier draft's, is
    not met merely because some key signed.

  Rust paths are as in `Model.lean`.
-/
import VectorModel.Model

namespace VectorModel

variable {C : Crypto}

/-! ## The scheme table -/

/-- The lookup table `Scheme.ofId`, the model's copy of `schemes::scheme`
    (`schemes/mod.rs:46-57`), maps 0 to no scheme. This is a fact about the table only: the
    model's accounts carry a `Scheme` directly and never decode a header byte, so nothing
    here proves how the program classifies an account. -/
theorem zero_is_no_scheme : Scheme.ofId 0 = none := rfl

/-- The lookup table `Scheme.ofId` inverts `Scheme.id`: each scheme's byte maps back to that
    scheme. Like `zero_is_no_scheme`, a fact about the table only. -/
theorem ofId_id (s : Scheme) : Scheme.ofId s.id = some s := by cases s <;> rfl

/-! ## Updating a state -/

theorem State.set_same (st : State) (a : Bytes) (x : Acct) : (st.set a x).acct a = x := by
  simp [State.set]

theorem State.set_other (st : State) {a b : Bytes} (x : Acct) (h : b ≠ a) :
    (st.set a x).acct b = st.acct b := by
  simp [State.set, h]

/-! ## One scheme step (`SigningScheme::advance`) -/

/-- **No step without a verification.** A scheme step that succeeds had `C.verify` accept the
    signature under the account's scheme and current key, over exactly the bytes it was
    given. -/
theorem schemeAdvance_verified {v v' : VectorAcct} {msg nk sig : Bytes}
    (h : schemeAdvance C v msg nk sig = .ok v') : C.verify v.scheme v.key msg sig = true := by
  unfold schemeAdvance at h
  cases hs : v.scheme <;> simp only [hs] at h <;> repeat' split at h
  all_goals first | simp_all | skip

/-- A scheme step keeps the scheme, the nonce and the creation slot: it changes at most the
    key and the XMSS leaf counter. -/
theorem schemeAdvance_frame {v v' : VectorAcct} {msg nk sig : Bytes}
    (h : schemeAdvance C v msg nk sig = .ok v') :
    v'.scheme = v.scheme ∧ v'.nonce = v.nonce ∧ v'.created = v.created := by
  unfold schemeAdvance at h
  cases hs : v.scheme <;> simp only [hs] at h <;> repeat' split at h
  all_goals first
    | (simp only [Except.ok.injEq] at h; subst h; first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨hs, rfl, rfl⟩)
    | (simp at h; done)

/-- A step of Ed25519, EIP-191, secp256k1, Falcon-512 or ML-DSA-44 (the schemes that don't
    rotate) leaves the account exactly as it was. -/
theorem fixed_key_never_changes {v v' : VectorAcct} {msg nk sig : Bytes}
    (hr : v.scheme.rotates = false) (h : schemeAdvance C v msg nk sig = .ok v') : v' = v := by
  unfold schemeAdvance at h
  cases hs : v.scheme <;> simp only [hs] at h
  case winternitz => simp [hs, Scheme.rotates] at hr
  case xmss => simp [hs, Scheme.rotates] at hr
  all_goals
    split at h
    · simp only [Except.ok.injEq] at h; exact h.symm
    · simp at h

/-- **Winternitz: consecutive keys differ.** A successful step installs the next key, and the
    next key is never the key that just signed (`schemes/winternitz.rs:38-41`). Nothing
    compares it with earlier keys, so this is a fact about consecutive keys only: A → B → A
    is accepted, and A signs a second time (`Examples`, `Readme.md:125`). -/
theorem winternitz_key_changes {v v' : VectorAcct} {msg nk sig : Bytes}
    (hv : v.scheme = .winternitz) (h : schemeAdvance C v msg nk sig = .ok v') :
    v'.key = nk ∧ nk ≠ v.key := by
  simp only [schemeAdvance, hv] at h
  split at h
  · split at h
    · simp at h
    · rename_i hne
      simp only [Except.ok.injEq] at h
      subst h
      exact ⟨rfl, hne⟩
  · simp at h

/-- An XMSS step that succeeds signed at a leaf at or above the account's counter
    (`schemes/xmss.rs:39-41`). -/
theorem xmss_leaf_ge_nextLeaf {v v' : VectorAcct} {msg nk sig : Bytes}
    (hv : v.scheme = .xmss) (h : schemeAdvance C v msg nk sig = .ok v') :
    v.nextLeaf ≤ C.leaf sig := by
  simp only [schemeAdvance, hv] at h
  split at h
  · simp at h
  · omega

/-- An XMSS step installs the next key it names: a new key when it differs from the current
    one, the current key when it doesn't (`schemes/xmss.rs:46-56`). -/
theorem xmss_key_after {v v' : VectorAcct} {msg nk sig : Bytes}
    (hv : v.scheme = .xmss) (h : schemeAdvance C v msg nk sig = .ok v') : v'.key = nk := by
  simp only [schemeAdvance, hv] at h
  split at h
  · simp at h
  · split at h
    · split at h
      · simp only [Except.ok.injEq] at h
        subst h
        rfl
      · rename_i hne
        split at h
        · simp only [Except.ok.injEq] at h
          subst h
          exact (Decidable.of_not_not hne).symm
        · simp at h
    · simp at h

/-- **XMSS: while the key is kept, the counter moves past the leaf that signed.** A step that
    keeps the key signed at a leaf at or above the counter, and moves the counter to just past
    that leaf, which leaves it below 256 (`schemes/xmss.rs:39-56`). A rotation instead resets
    the counter to 0 (`xmss_rotation_resets_leaf`), so rotating back to an earlier key reopens
    its leaves (`Examples`, `Readme.md:125`). -/
theorem xmss_keep_moves_leaf_forward {v v' : VectorAcct} {msg nk sig : Bytes}
    (hv : v.scheme = .xmss) (h : schemeAdvance C v msg nk sig = .ok v') (hk : v'.key = v.key) :
    v.nextLeaf ≤ C.leaf sig ∧ v'.nextLeaf = C.leaf sig + 1 ∧ v'.nextLeaf < leaves := by
  simp only [schemeAdvance, hv] at h
  split at h
  · simp at h
  · rename_i hleaf
    split at h
    · split at h
      · rename_i hne
        simp only [Except.ok.injEq] at h
        subst h
        exact absurd hk hne
      · split at h
        · rename_i hlt
          simp only [Except.ok.injEq] at h
          subst h
          exact ⟨by omega, rfl, hlt⟩
        · simp at h
    · simp at h

/-- **XMSS: a new key starts at leaf 0.** -/
theorem xmss_rotation_resets_leaf {v v' : VectorAcct} {msg nk sig : Bytes}
    (hv : v.scheme = .xmss) (h : schemeAdvance C v msg nk sig = .ok v') (hk : v'.key ≠ v.key) :
    v'.key = nk ∧ v'.nextLeaf = 0 := by
  simp only [schemeAdvance, hv] at h
  split at h
  · simp at h
  · split at h
    · split at h
      · simp only [Except.ok.injEq] at h
        subst h
        exact ⟨rfl, rfl⟩
      · split at h
        · simp only [Except.ok.injEq] at h
          subst h
          exact absurd rfl hk
        · simp at h
    · simp at h

/-- **XMSS: after the last leaf the key must change.** -/
theorem xmss_last_leaf_rotates {v v' : VectorAcct} {msg nk sig : Bytes}
    (hv : v.scheme = .xmss) (h : schemeAdvance C v msg nk sig = .ok v')
    (hlast : C.leaf sig + 1 = leaves) : v'.key ≠ v.key := by
  intro hk
  have := (xmss_keep_moves_leaf_forward hv h hk).2
  omega

/-- **XMSS: two steps under a kept key sign at increasing leaves.** If the first of two
    consecutive steps keeps the key, the second signs at a higher leaf than the first. Nothing
    of the kind holds across a rotation: a new key starts at leaf 0, and rotating back to an
    earlier key reopens the leaves it used (`Examples`, `Readme.md:125`). -/
theorem xmss_two_steps_distinct_leaves {v v₁ v₂ : VectorAcct}
    {msg₁ nk₁ sig₁ msg₂ nk₂ sig₂ : Bytes}
    (hv : v.scheme = .xmss) (h₁ : schemeAdvance C v msg₁ nk₁ sig₁ = .ok v₁)
    (hk : v₁.key = v.key) (h₂ : schemeAdvance C v₁ msg₂ nk₂ sig₂ = .ok v₂) :
    C.leaf sig₁ < C.leaf sig₂ := by
  have hv₁ : v₁.scheme = .xmss := (schemeAdvance_frame h₁).1.trans hv
  have h₁' := (xmss_keep_moves_leaf_forward hv h₁ hk).2.1
  have h₂' := xmss_leaf_ge_nextLeaf hv₁ h₂
  omega

/-! ## One signer of an `Advance` -/

/-- **Over the account's own nonce.** If an entry with no nonce account succeeds from `st`,
    then `st` holds a vector account `v` at `e.vector`; `C.verify` accepted `e.sig` under `v`'s
    scheme and key over `"vector:" ‖ SHA256(message ‖ v.nonce ‖ address ‖ next_key)`; and the
    account now holds that step's result, with that digest as its nonce. -/
theorem advanceEntry_own {m : Bytes} {slot : Nat} {st st' : State} {e : Entry}
    (h : advanceEntry C m slot st e = .ok st') (hno : e.nonceAcct = none) :
    ∃ v v', st.acct e.vector = .vector v ∧
      C.verify v.scheme v.key (signed (digestOf C m v.nonce e.vector e.nextKey)) e.sig = true ∧
      schemeAdvance C v (signed (digestOf C m v.nonce e.vector e.nextKey)) e.nextKey e.sig
        = .ok v' ∧
      st'.acct e.vector = .vector { v' with nonce := digestOf C m v.nonce e.vector e.nextKey } := by
  unfold advanceEntry at h
  cases hv : st.acct e.vector with
  | vector v =>
    simp only [hv, hno] at h
    split at h
    · simp at h
    · split at h
      · rename_i v' hsa
        simp only [Except.ok.injEq] at h
        subst h
        exact ⟨v, v', rfl, schemeAdvance_verified hsa, hsa, State.set_same _ _ _⟩
      · simp at h
  | nonce n => simp [hv] at h
  | other => simp [hv] at h

/-- **Over a nonce account.** If an entry over the nonce account `na` succeeds from `st`, then
    `st` holds a vector account `v` at `e.vector` and a nonce account `n` at `na`, which belongs
    to this vector and was created before `slot`; `C.verify` accepted `e.sig` under `v`'s scheme
    and key over the digest built on `SHA256(n.nonce ‖ v.nonce)`; the nonce account now holds
    that digest as its nonce; and the vector account now holds `v'`, the result of `v`'s scheme
    step over that digest (`advance.rs:124-129`), whose own nonce is `v.nonce`. -/
theorem advanceEntry_nonceAcct {m : Bytes} {slot : Nat} {st st' : State} {e : Entry}
    {na : Bytes} (h : advanceEntry C m slot st e = .ok st') (hna : e.nonceAcct = some na) :
    ∃ v n v', st.acct e.vector = .vector v ∧ st.acct na = .nonce n ∧
      n.vector = e.vector ∧ n.created < slot ∧
      C.verify v.scheme v.key
        (signed (digestOf C m (signedNonce C n.nonce v.nonce) e.vector e.nextKey)) e.sig = true ∧
      st'.acct na =
        .nonce { n with nonce := digestOf C m (signedNonce C n.nonce v.nonce) e.vector e.nextKey } ∧
      st'.acct e.vector = .vector v' ∧ v'.nonce = v.nonce ∧
      schemeAdvance C v (signed (digestOf C m (signedNonce C n.nonce v.nonce) e.vector e.nextKey))
        e.nextKey e.sig = .ok v' := by
  unfold advanceEntry at h
  cases hv : st.acct e.vector with
  | vector v =>
    simp only [hv, hna] at h
    split at h
    · simp at h
    · cases hn : st.acct na with
      | nonce n =>
        simp only [hn] at h
        split at h
        · simp at h
        · rename_i hvec
          split at h
          · simp at h
          · rename_i hfresh
            split at h
            · rename_i v' hsa
              simp only [Except.ok.injEq] at h
              subst h
              have hne : e.vector ≠ na := by
                intro heq; rw [heq, hn] at hv; cases hv
              refine ⟨v, n, v', rfl, rfl, by simpa using hvec, by omega,
                schemeAdvance_verified hsa, State.set_same _ _ _, ?_,
                (schemeAdvance_frame hsa).2.1, hsa⟩
              rw [State.set_other _ _ hne, State.set_same]
            · simp at h
      | vector _ => simp [hn] at h
      | other => simp [hn] at h
  | nonce n => simp [hv] at h
  | other => simp [hv] at h

/-- An entry that succeeds read a vector account at `e.vector`. -/
theorem advanceEntry_reads_vector {m : Bytes} {slot : Nat} {st st' : State} {e : Entry}
    (h : advanceEntry C m slot st e = .ok st') : ∃ v, st.acct e.vector = .vector v := by
  unfold advanceEntry at h
  cases hv : st.acct e.vector with
  | vector v => exact ⟨v, rfl⟩
  | nonce n => simp [hv] at h
  | other => simp [hv] at h

/-- An entry that succeeds ran its scheme's step, over some bytes, on the vector account `v` it
    read, and left that step's result at `e.vector` with some nonce (`advanceEntry_own` and
    `advanceEntry_nonceAcct` say which bytes and which nonce). -/
theorem advanceEntry_step {m : Bytes} {slot : Nat} {st st' : State} {e : Entry}
    {v : VectorAcct} (h : advanceEntry C m slot st e = .ok st')
    (hv : st.acct e.vector = .vector v) :
    ∃ msg v' nonce, schemeAdvance C v msg e.nextKey e.sig = .ok v' ∧
      st'.acct e.vector = .vector { v' with nonce := nonce } := by
  unfold advanceEntry at h
  rw [hv] at h
  simp only at h
  split at h
  · simp at h
  · cases hna : e.nonceAcct with
    | none =>
      simp only [hna] at h
      split at h
      · rename_i v' hsa
        simp only [Except.ok.injEq] at h
        subst h
        exact ⟨_, v', _, hsa, State.set_same _ _ _⟩
      · simp at h
    | some na =>
      simp only [hna] at h
      cases hn : st.acct na with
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
              have hne : e.vector ≠ na := by
                intro heq; rw [heq, hn] at hv; cases hv
              refine ⟨_, v', v'.nonce, hsa, ?_⟩
              rw [State.set_other _ _ hne, State.set_same]
            · simp at h
      | vector _ => simp [hn] at h
      | other => simp [hn] at h

/-- An entry that succeeds leaves a vector account at `e.vector`. -/
theorem advanceEntry_writes_vector {m : Bytes} {slot : Nat} {st st' : State} {e : Entry}
    (h : advanceEntry C m slot st e = .ok st') : ∃ v', st'.acct e.vector = .vector v' := by
  obtain ⟨v, hv⟩ := advanceEntry_reads_vector h
  obtain ⟨_, v', nonce, _, hst'⟩ := advanceEntry_step h hv
  exact ⟨_, hst'⟩

/-- **An entry touches only its own accounts.** A successful entry leaves every account other
    than its vector account and its nonce account exactly as it was. -/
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
        · simp only [Except.ok.injEq] at h; subst h; exact State.set_other _ _ hb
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
                rw [State.set_other _ _ hbna, State.set_other _ _ hb]
              · simp at h
        | vector _ => simp [hn] at h
        | other => simp [hn] at h
  | nonce n => simp [hv] at h
  | other => simp [hv] at h

/-- `y` is the same kind of account as `x`, with the fields `Advance` never writes unchanged:
    for a vector account its scheme and creation slot, for a nonce account the vector it
    belongs to and its creation slot. -/
def Acct.SameShape : Acct → Acct → Prop
  | .vector v, .vector v' => v'.scheme = v.scheme ∧ v'.created = v.created
  | .nonce n, .nonce n' => n'.vector = n.vector ∧ n'.created = n.created
  | .other, .other => True
  | _, _ => False

theorem Acct.SameShape.refl : ∀ x : Acct, x.SameShape x
  | .vector _ => ⟨rfl, rfl⟩
  | .nonce _ => ⟨rfl, rfl⟩
  | .other => trivial

theorem Acct.SameShape.trans {x y z : Acct} (h₁ : x.SameShape y) (h₂ : y.SameShape z) :
    x.SameShape z := by
  cases x <;> cases y <;> cases z <;> simp only [Acct.SameShape] at h₁ h₂ ⊢ <;>
    first
      | exact ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩
      | trivial

/-- **An entry changes no account's kind.** After a successful entry every address holds the
    same kind of account as before, vector accounts with the same scheme and nonce accounts
    belonging to the same vector. -/
theorem advanceEntry_shape {m : Bytes} {slot : Nat} {st st' : State} {e : Entry}
    (h : advanceEntry C m slot st e = .ok st') (b : Bytes) :
    (st.acct b).SameShape (st'.acct b) := by
  by_cases hb : b = e.vector
  · subst hb
    obtain ⟨v, hv⟩ := advanceEntry_reads_vector h
    obtain ⟨_, v', _, hsa, hst'⟩ := advanceEntry_step h hv
    rw [hv, hst']
    exact ⟨(schemeAdvance_frame hsa).1, (schemeAdvance_frame hsa).2.2⟩
  · by_cases hna : e.nonceAcct = some b
    · obtain ⟨_, n, _, _, hn, _, _, _, hn', _⟩ := advanceEntry_nonceAcct h hna
      rw [hn, hn']
      exact ⟨rfl, rfl⟩
    · rw [advanceEntry_frame h hb hna]
      exact Acct.SameShape.refl _

/-! ## Folds: the state before each entry -/

/-- **The state before entry `k`.** If a fold in `Except` succeeds, then for each element
    `x` at index `k` the fold over the elements before it succeeded with some state `t`, and
    the step on `x` succeeded from that `t`. -/
theorem foldlM_ok_at {α β ε : Type} {f : β → α → Except ε β} :
    ∀ {l : List α} {s s' : β}, l.foldlM f s = .ok s' →
      ∀ k x, l[k]? = some x → ∃ t t', (l.take k).foldlM f s = .ok t ∧ f t x = .ok t'
  | [], _, _, _, k, x, hk => by simp at hk
  | y :: ys, s, s', h, k, x, hk => by
    rw [List.foldlM_cons] at h
    cases hf : f s y with
    | error err => rw [hf] at h; cases h
    | ok s₁ =>
      rw [hf] at h
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        exact ⟨s, s₁, rfl, hf⟩
      | succ k =>
        simp only [List.getElem?_cons_succ] at hk
        obtain ⟨t, t', ht, ht'⟩ := foldlM_ok_at h k x hk
        refine ⟨t, t', ?_, ht'⟩
        rw [List.take_succ_cons, List.foldlM_cons, hf]
        exact ht

/-- The same, splitting the list around the element: the fold over `pre` reaches `t`, the
    step on `x` goes from `t` to `t'`, and the fold over `post` goes on from `t'`. -/
theorem foldlM_split {α β ε : Type} {f : β → α → Except ε β} {x : α} {post : List α} :
    ∀ {pre : List α} {s s' : β}, (pre ++ x :: post).foldlM f s = .ok s' →
      ∃ t t', pre.foldlM f s = .ok t ∧ f t x = .ok t' ∧ post.foldlM f t' = .ok s'
  | [], s, s', h => by
    rw [List.nil_append, List.foldlM_cons] at h
    cases hx : f s x with
    | error err => rw [hx] at h; cases h
    | ok t' => rw [hx] at h; exact ⟨s, t', rfl, hx, h⟩
  | y :: ys, s, s', h => by
    rw [List.cons_append, List.foldlM_cons] at h
    cases hy : f s y with
    | error err => rw [hy] at h; cases h
    | ok s₁ =>
      rw [hy] at h
      obtain ⟨t, t', ht, hx, hpost⟩ := foldlM_split h
      exact ⟨t, t', by rw [List.foldlM_cons, hy]; exact ht, hx, hpost⟩

/-- An element of a list satisfying `p` has a first occurrence: the list splits as
    `pre ++ x :: post` with `p x` and no element of `pre` satisfying `p`. -/
theorem exists_first_mem {α : Type} (p : α → Prop) [DecidablePred p] :
    ∀ {l : List α}, (∃ x ∈ l, p x) →
      ∃ pre x post, l = pre ++ x :: post ∧ (∀ y ∈ pre, ¬ p y) ∧ p x
  | [], ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | y :: ys, hex => by
    by_cases hy : p y
    · exact ⟨[], y, ys, rfl, by simp, hy⟩
    · obtain ⟨x, hx, hpx⟩ := hex
      have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact absurd hpx hy
        · exact h
      obtain ⟨pre, z, post, rfl, hpre, hz⟩ := exists_first_mem p ⟨x, hx', hpx⟩
      refine ⟨y :: pre, z, post, rfl, ?_, hz⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hy
      · exact hpre w hw

/-- **Entries for other accounts leave a vector account alone.** If a run of entries, none of
    them for `a`, ends with a vector account `v` at `a`, then `a` held that same `v` before
    the run. -/
theorem foldlM_vector_frame {m : Bytes} {slot : Nat} {a : Bytes} {v : VectorAcct} :
    ∀ {pre : List Entry} {st t : State}, pre.foldlM (advanceEntry C m slot) st = .ok t →
      (∀ x ∈ pre, x.vector ≠ a) → t.acct a = .vector v → st.acct a = .vector v
  | [], st, t, h, _, ht => by cases h; exact ht
  | x :: rest, st, t, h, hpre, ht => by
    rw [List.foldlM_cons] at h
    cases hx : advanceEntry C m slot st x with
    | error err => rw [hx] at h; cases h
    | ok s₁ =>
      rw [hx] at h
      have ih := foldlM_vector_frame h (fun y hy => hpre y (List.mem_cons_of_mem _ hy)) ht
      have hxa : x.vector ≠ a := hpre x List.mem_cons_self
      by_cases hna : x.nonceAcct = some a
      · obtain ⟨_, _, _, _, _, _, _, _, hs, _⟩ := advanceEntry_nonceAcct hx hna
        rw [hs] at ih
        cases ih
      · rw [advanceEntry_frame hx (fun hh => hxa hh.symm) hna] at ih
        exact ih

/-- **Entries for other vectors leave a nonce account alone.** If a run of entries, none of
    them for the vector `n.vector`, ends with the nonce account `n` at `na`, then `na` held that
    same `n` before the run. (An entry for another vector can only use `na` as its nonce
    account if `na` belongs to that other vector, and a nonce account never changes vector.) -/
theorem foldlM_nonce_frame {m : Bytes} {slot : Nat} {na : Bytes} {n : NonceAcct} :
    ∀ {pre : List Entry} {st t : State}, pre.foldlM (advanceEntry C m slot) st = .ok t →
      (∀ x ∈ pre, x.vector ≠ n.vector) → t.acct na = .nonce n → st.acct na = .nonce n
  | [], st, t, h, _, ht => by cases h; exact ht
  | x :: rest, st, t, h, hpre, ht => by
    rw [List.foldlM_cons] at h
    cases hx : advanceEntry C m slot st x with
    | error err => rw [hx] at h; cases h
    | ok s₁ =>
      rw [hx] at h
      have ih := foldlM_nonce_frame h (fun y hy => hpre y (List.mem_cons_of_mem _ hy)) ht
      by_cases hxv : x.vector = na
      · obtain ⟨v', hv'⟩ := advanceEntry_writes_vector hx
        rw [hxv, ih] at hv'
        cases hv'
      · by_cases hna : x.nonceAcct = some na
        · obtain ⟨_, n₀, _, _, _, hvec, _, _, hs, _⟩ := advanceEntry_nonceAcct hx hna
          rw [hs] at ih
          injection ih with ih
          have : n.vector = x.vector := by rw [← ih]; exact hvec
          exact absurd this.symm (hpre x List.mem_cons_self)
        · rw [advanceEntry_frame hx (fun hh => hxv hh.symm) hna] at ih
          exact ih

/-- A run of entries changes no account's kind (`advanceEntry_shape`, entry by entry). -/
theorem foldlM_shape {m : Bytes} {slot : Nat} :
    ∀ {l : List Entry} {st st' : State}, l.foldlM (advanceEntry C m slot) st = .ok st' →
      ∀ b, (st.acct b).SameShape (st'.acct b)
  | [], st, st', h, b => by cases h; exact Acct.SameShape.refl _
  | x :: rest, st, st', h, b => by
    rw [List.foldlM_cons] at h
    cases hx : advanceEntry C m slot st x with
    | error err => rw [hx] at h; cases h
    | ok s₁ =>
      rw [hx] at h
      exact (advanceEntry_shape hx b).trans (foldlM_shape h b)

/-! ## A whole `Advance` -/

/-- A successful `Advance` ran no later than its `valid_until`, listed at least one entry, and
    its run of entries, from the state it started in, succeeded with its final state. -/
theorem advance_ok {slot vu : Nat} {m : Bytes} {es : List Entry} {st st' : State}
    (h : advance C slot vu m es st = .ok st') :
    slot ≤ vu ∧ es ≠ [] ∧ es.foldlM (advanceEntry C m slot) st = .ok st' := by
  unfold advance at h
  split at h
  · simp at h
  · rename_i hexp
    split at h
    · simp at h
    · rename_i hne
      exact ⟨by omega, fun he => hne (by simp [he]), h⟩

/-- **The state before entry `k` of an `Advance`.** If an `Advance` succeeds from `st`, then for
    its entry `e` at index `k`, the entries before `k` ran from `st` to some state `t`, and `e`
    succeeded from that `t`. -/
theorem advance_entry_at {slot vu : Nat} {m : Bytes} {es : List Entry} {st st' : State}
    {k : Nat} {e : Entry} (h : advance C slot vu m es st = .ok st') (hk : es[k]? = some e) :
    ∃ t t', (es.take k).foldlM (advanceEntry C m slot) st = .ok t ∧
      advanceEntry C m slot t e = .ok t' :=
  foldlM_ok_at (advance_ok h).2.2 k e hk

/-- **Each listed account's first entry verified under the key the account held when the
    `Advance` started.** If an
    `Advance` succeeds from `st`, it ran no later than its `valid_until`, and for each account
    `a` it lists, its first entry `e` for `a` (`es = pre ++ e :: post`, no entry of `pre` for
    `a`) satisfies, in `st` itself: `a` holds a vector account `v`, and either
    * `e` is over `a`'s own nonce, and `C.verify` accepted `e.sig` under `v`'s scheme and key
      over `"vector:" ‖ SHA256(message ‖ v.nonce ‖ a ‖ e.nextKey)`, or
    * `e` is over a nonce account `na` that in `st` is a nonce account `n` of `a` created
      before `slot`, and `C.verify` accepted `e.sig` under `v`'s scheme and key over the digest
      built on `SHA256(n.nonce ‖ v.nonce)`.

    Later entries for `a` verify against what earlier ones stored (`advance.rs:39-40`) and are
    not described here. -/
theorem advance_signed_by_current_key {slot vu : Nat} {m : Bytes} {es : List Entry}
    {st st' : State} {a : Bytes} (h : advance C slot vu m es st = .ok st')
    (ha : ∃ e₀ ∈ es, e₀.vector = a) :
    slot ≤ vu ∧ ∃ pre e post, es = pre ++ e :: post ∧ (∀ x ∈ pre, x.vector ≠ a) ∧
      e.vector = a ∧ ∃ v, st.acct a = .vector v ∧
        ((e.nonceAcct = none ∧
            C.verify v.scheme v.key (signed (digestOf C m v.nonce a e.nextKey)) e.sig = true) ∨
         (∃ na n, e.nonceAcct = some na ∧ st.acct na = .nonce n ∧ n.vector = a ∧
            n.created < slot ∧
            C.verify v.scheme v.key
              (signed (digestOf C m (signedNonce C n.nonce v.nonce) a e.nextKey)) e.sig
              = true)) := by
  obtain ⟨hexp, -, hfold⟩ := advance_ok h
  obtain ⟨pre, e, post, rfl, hpre, hea⟩ := exists_first_mem (fun x : Entry => x.vector = a) ha
  refine ⟨hexp, pre, e, post, rfl, hpre, hea, ?_⟩
  subst hea
  obtain ⟨t, t', ht, he, -⟩ := foldlM_split hfold
  cases hna : e.nonceAcct with
  | none =>
    obtain ⟨v, v', hv, hver, -, -⟩ := advanceEntry_own he hna
    exact ⟨v, foldlM_vector_frame ht hpre hv, .inl ⟨rfl, hver⟩⟩
  | some na =>
    obtain ⟨v, n, v', hv, hn, hnv, hcr, hver, -, -, -⟩ := advanceEntry_nonceAcct he hna
    refine ⟨v, foldlM_vector_frame ht hpre hv, .inr ⟨na, n, rfl, ?_, hnv, hcr, hver⟩⟩
    exact foldlM_nonce_frame ht (fun x hx => by rw [hnv]; exact hpre x hx) hn

/-- **XMSS listed twice: a kept key signs at increasing leaves.** Take two consecutive entries
    `e₁`, `e₂` of one `Advance` for the account `a` (no entry for `a` between them), which is an
    XMSS account when the `Advance` starts. Let `t₁` be the state before `e₁` and `v₁` the
    account there. If `e₁` names `v₁`'s key as its next key (keeps it), `e₂` signed at a higher
    leaf than `e₁`. -/
theorem xmss_listed_twice {slot vu : Nat} {m : Bytes} {pre mid post : List Entry}
    {e₁ e₂ : Entry} {st st' : State} {a : Bytes} {v : VectorAcct}
    (h : advance C slot vu m (pre ++ e₁ :: (mid ++ e₂ :: post)) st = .ok st')
    (h₁ : e₁.vector = a) (h₂ : e₂.vector = a) (hmid : ∀ x ∈ mid, x.vector ≠ a)
    (hv : st.acct a = .vector v) (hx : v.scheme = .xmss) :
    ∃ t₁ v₁, pre.foldlM (advanceEntry C m slot) st = .ok t₁ ∧ t₁.acct a = .vector v₁ ∧
      (e₁.nextKey = v₁.key → C.leaf e₁.sig < C.leaf e₂.sig) := by
  obtain ⟨-, -, hfold⟩ := advance_ok h
  obtain ⟨t₁, s₁, ht₁, he₁, hrest⟩ := foldlM_split hfold
  obtain ⟨t₂, s₂, ht₂, he₂, -⟩ := foldlM_split hrest
  subst h₁
  obtain ⟨v₁, hv₁⟩ := advanceEntry_reads_vector he₁
  refine ⟨t₁, v₁, ht₁, hv₁, fun hkeep => ?_⟩
  -- The account is still XMSS before `e₁`.
  have hsh := foldlM_shape ht₁ e₁.vector
  rw [hv, hv₁] at hsh
  simp only [Acct.SameShape] at hsh
  have hx₁ : v₁.scheme = .xmss := hsh.1.trans hx
  -- `e₁`'s step keeps the key, so it moves the counter just past its leaf.
  obtain ⟨_, w₁, n₁, hsa₁, hs₁⟩ := advanceEntry_step he₁ hv₁
  have hkept : w₁.key = v₁.key := (xmss_key_after hx₁ hsa₁).trans hkeep
  have hleaf₁ := (xmss_keep_moves_leaf_forward hx₁ hsa₁ hkept).2.1
  -- `e₂` reads what `e₁` wrote: the entries between them leave the account alone.
  obtain ⟨v₂, hv₂⟩ := advanceEntry_reads_vector he₂
  have hv₂' : t₂.acct e₁.vector = .vector v₂ := by rw [← h₂]; exact hv₂
  have hmid' := foldlM_vector_frame ht₂ hmid hv₂'
  rw [hs₁] at hmid'
  injection hmid' with hw
  obtain ⟨_, w₂, _, hsa₂, -⟩ := advanceEntry_step he₂ hv₂
  have hx₂ : v₂.scheme = .xmss := by rw [← hw]; exact (schemeAdvance_frame hsa₁).1.trans hx₁
  have hleaf₂ := xmss_leaf_ge_nextLeaf hx₂ hsa₂
  rw [← hw] at hleaf₂
  simp only at hleaf₂
  omega

/-- **XMSS: the first two listings, about the starting state.** If an `Advance` lists the XMSS
    account `a` (XMSS in the state `st` it starts from) at `e₁` and then at `e₂`, with no entry
    for `a` before `e₁` or between them, and `e₁` names `a`'s key in `st` as its next key, then
    `e₂` signed at a higher leaf than `e₁`. -/
theorem xmss_first_two_listings {slot vu : Nat} {m : Bytes} {pre mid post : List Entry}
    {e₁ e₂ : Entry} {st st' : State} {a : Bytes} {v : VectorAcct}
    (h : advance C slot vu m (pre ++ e₁ :: (mid ++ e₂ :: post)) st = .ok st')
    (hpre : ∀ x ∈ pre, x.vector ≠ a) (h₁ : e₁.vector = a) (hmid : ∀ x ∈ mid, x.vector ≠ a)
    (h₂ : e₂.vector = a) (hv : st.acct a = .vector v) (hx : v.scheme = .xmss)
    (hkeep : e₁.nextKey = v.key) : C.leaf e₁.sig < C.leaf e₂.sig := by
  obtain ⟨t₁, v₁, ht₁, hv₁, himp⟩ := xmss_listed_twice h h₁ h₂ hmid hv hx
  have hst := foldlM_vector_frame ht₁ hpre hv₁
  rw [hv] at hst
  injection hst with hst
  subst hst
  exact himp hkeep

/-! ## No nonce account belongs to a rotating vector -/

/-- **No nonce account belongs to a Winternitz or XMSS vector.** Whenever `na` holds a nonce
    account `n` and `n.vector` holds a vector account `v`, `v`'s scheme does not rotate.

    The program keeps this true: `InitializeNonce` refuses a vector whose `next_key_len` is not
    0, that is, a Winternitz or XMSS one (`KeyRotates`, `initialize_nonce.rs:56-60`), and a
    vector's address is derived from its scheme byte (`initialize.rs:93-98`), so, as
    `initialize_nonce.rs:56-57` notes, the check holds for as long as the address does (barring
    a SHA-256 collision in the address derivation). Account creation is not modelled in this
    file, so here it is a hypothesis, which `advance` and `execTx` preserve. -/
def NonceAcctsFixedKey (st : State) : Prop :=
  ∀ na n v, st.acct na = .nonce n → st.acct n.vector = .vector v → v.scheme.rotates = false

/-- Any change that keeps every account's kind (`Acct.SameShape`) keeps `NonceAcctsFixedKey`. -/
theorem NonceAcctsFixedKey.of_shape {st st' : State}
    (hsh : ∀ b, (st.acct b).SameShape (st'.acct b)) (hi : NonceAcctsFixedKey st) :
    NonceAcctsFixedKey st' := by
  intro na n' v' hn' hv'
  have h₁ := hsh na
  have h₂ := hsh n'.vector
  rw [hn'] at h₁
  rw [hv'] at h₂
  cases hn : st.acct na with
  | vector _ => rw [hn] at h₁; simp only [Acct.SameShape] at h₁
  | other => rw [hn] at h₁; simp only [Acct.SameShape] at h₁
  | nonce n =>
    rw [hn] at h₁
    simp only [Acct.SameShape] at h₁
    cases hv : st.acct n'.vector with
    | nonce _ => rw [hv] at h₂; simp only [Acct.SameShape] at h₂
    | other => rw [hv] at h₂; simp only [Acct.SameShape] at h₂
    | vector v =>
      rw [hv] at h₂
      simp only [Acct.SameShape] at h₂
      rw [h₂.1]
      exact hi na n v hn (by rw [← h₁.1]; exact hv)

/-- A successful entry preserves `NonceAcctsFixedKey`. -/
theorem advanceEntry_preserves_NonceAcctsFixedKey {m : Bytes} {slot : Nat} {st st' : State}
    {e : Entry} (h : advanceEntry C m slot st e = .ok st') (hi : NonceAcctsFixedKey st) :
    NonceAcctsFixedKey st' :=
  hi.of_shape (advanceEntry_shape h)

/-- A successful `Advance` preserves `NonceAcctsFixedKey`. -/
theorem advance_preserves_NonceAcctsFixedKey {slot vu : Nat} {m : Bytes} {es : List Entry}
    {st st' : State} (h : advance C slot vu m es st = .ok st') (hi : NonceAcctsFixedKey st) :
    NonceAcctsFixedKey st' :=
  hi.of_shape (foldlM_shape (advance_ok h).2.2)

/-- **Under `NonceAcctsFixedKey`, a rotating vector signs over its own nonce.** A successful
    entry for a Winternitz or XMSS vector account `v` has no nonce account, and the vector's
    own nonce becomes the entry's digest. -/
theorem rotating_entry_signs_own_nonce {m : Bytes} {slot : Nat} {st st' : State} {e : Entry}
    {v : VectorAcct} (hi : NonceAcctsFixedKey st) (h : advanceEntry C m slot st e = .ok st')
    (hv : st.acct e.vector = .vector v) (hr : v.scheme.rotates = true) :
    e.nonceAcct = none ∧ ∃ v', st'.acct e.vector = .vector v' ∧
      v'.nonce = digestOf C m v.nonce e.vector e.nextKey := by
  cases hna : e.nonceAcct with
  | some na =>
    obtain ⟨v₀, n, _, hv₀, hn, hnv, -⟩ := advanceEntry_nonceAcct h hna
    rw [hv] at hv₀
    injection hv₀ with hv₀
    subst hv₀
    have := hi na n v hn (by rw [hnv]; exact hv)
    rw [hr] at this
    cases this
  | none =>
    obtain ⟨v₀, v', hv₀, -, -, hst'⟩ := advanceEntry_own h hna
    rw [hv] at hv₀
    injection hv₀ with hv₀
    subst hv₀
    exact ⟨rfl, _, hst', rfl⟩

/-- **The same for a whole `Advance`.** If an `Advance` succeeds from a state satisfying
    `NonceAcctsFixedKey`, every entry for an account that is a Winternitz or XMSS vector when
    the `Advance` starts has no nonce account. -/
theorem advance_rotating_signs_own_nonce {slot vu : Nat} {m : Bytes} {es : List Entry}
    {st st' : State} {e : Entry} {v : VectorAcct} (hi : NonceAcctsFixedKey st)
    (h : advance C slot vu m es st = .ok st') (he : e ∈ es)
    (hv : st.acct e.vector = .vector v) (hr : v.scheme.rotates = true) : e.nonceAcct = none := by
  obtain ⟨-, -, hfold⟩ := advance_ok h
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem he
  obtain ⟨t, t', ht, he', -⟩ := foldlM_split hfold
  have hit : NonceAcctsFixedKey t := hi.of_shape (foldlM_shape ht)
  obtain ⟨vt, hvt⟩ := advanceEntry_reads_vector he'
  have hsh := foldlM_shape ht e.vector
  rw [hv, hvt] at hsh
  simp only [Acct.SameShape] at hsh
  exact (rotating_entry_signs_own_nonce hit he' hvt (by rw [hsh.1]; exact hr)).1

/-- **Under `NonceAcctsFixedKey`, an entry over a nonce account leaves its vector account exactly
    as it was** (a sharper `advanceEntry_nonceAcct`: the vector's scheme does not rotate, so its
    step changes nothing). -/
theorem nonceAcct_entry_keeps_vector {m : Bytes} {slot : Nat} {st st' : State} {e : Entry}
    {na : Bytes} (hi : NonceAcctsFixedKey st) (h : advanceEntry C m slot st e = .ok st')
    (hna : e.nonceAcct = some na) : st'.acct e.vector = st.acct e.vector := by
  obtain ⟨v, n, v'', hv, hn, hnv, -, -, -, hst', hnonce, -⟩ := advanceEntry_nonceAcct h hna
  have hfixed := hi na n v hn (by rw [hnv]; exact hv)
  obtain ⟨_, v', nonce, hsa, hst''⟩ := advanceEntry_step h hv
  have hvv := fixed_key_never_changes hfixed hsa
  subst hvv
  rw [hst''] at hst'
  injection hst' with hw
  have : nonce = v'.nonce := by rw [← hnonce, ← hw]
  subst this
  rw [hst'', hv]

/-! ## Transactions -/

/-- An instruction other than an `Advance` that succeeds changes no account. -/
theorem execIx_eq_of_not_advance {slot p : Nat} {m : Bytes} {ixs : List Ix} {st st' : State}
    {ix : Ix} (hix : ∀ vu es, ix ≠ .advance vu es)
    (h : execIx C slot m ixs p st ix = .ok st') : st' = st := by
  cases ix with
  | advance vu es => exact absurd rfl (hix vu es)
  | passthrough s =>
    simp only [execIx] at h
    split at h
    · cases h; rfl
    · cases h
  | other => simp only [execIx] at h; cases h; rfl

/-- **The state before instruction `i`.** If a run of instructions succeeds, then for the
    instruction `ix` at index `i` of `rest`, the run of the instructions before it succeeded with
    some state `s₀`, and `ix` succeeded from that `s₀`. -/
theorem execFrom_ok_at {slot : Nat} {m : Bytes} {ixs : List Ix} :
    ∀ {rest : List Ix} {k : Nat} {st st' : State},
      execFrom C slot m ixs k rest st = .ok st' →
      ∀ i ix, rest[i]? = some ix →
        ∃ s₀ s₁, execFrom C slot m ixs k (rest.take i) st = .ok s₀ ∧
          execIx C slot m ixs (k + i) s₀ ix = .ok s₁
  | [], _, _, _, _, i, ix, hi => by simp at hi
  | y :: ys, k, st, st', h, i, ix, hi => by
    simp only [execFrom] at h
    split at h
    · rename_i s₁ hy
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact ⟨st, s₁, rfl, by simpa using hy⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi
        obtain ⟨s₀, s₂, h₀, hs⟩ := execFrom_ok_at h i ix hi
        refine ⟨s₀, s₂, ?_, by rw [show k + (i + 1) = k + 1 + i by omega]; exact hs⟩
        simp only [List.take_succ_cons, execFrom, hy]
        exact h₀
    · simp at h

/-- A run of instructions none of which is an `Advance` changes no account. -/
theorem execFrom_no_advance {slot : Nat} {m : Bytes} {ixs : List Ix} :
    ∀ {l : List Ix} {k : Nat} {st st' : State}, (∀ ix ∈ l, ∀ vu es, ix ≠ .advance vu es) →
      execFrom C slot m ixs k l st = .ok st' → st' = st
  | [], _, st, st', _, h => by cases h; rfl
  | ix :: rest, k, st, st', hl, h => by
    simp only [execFrom] at h
    split at h
    · rename_i s₁ hix
      have h₁ := execIx_eq_of_not_advance (hl ix List.mem_cons_self) hix
      subst h₁
      exact execFrom_no_advance (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h
    · cases h

/-- A run of instructions changes no account's kind. -/
theorem execFrom_shape {slot : Nat} {m : Bytes} {ixs : List Ix} :
    ∀ {rest : List Ix} {k : Nat} {st st' : State}, execFrom C slot m ixs k rest st = .ok st' →
      ∀ b, (st.acct b).SameShape (st'.acct b)
  | [], _, st, st', h, b => by cases h; exact Acct.SameShape.refl _
  | ix :: rest, k, st, st', h, b => by
    simp only [execFrom] at h
    split at h
    · rename_i s₁ hix
      refine Acct.SameShape.trans ?_ (execFrom_shape h b)
      cases ix with
      | advance vu es =>
        simp only [execIx] at hix
        exact foldlM_shape (advance_ok hix).2.2 b
      | passthrough s =>
        have := execIx_eq_of_not_advance (fun _ _ h => by cases h) hix
        subst this
        exact Acct.SameShape.refl _
      | other =>
        have := execIx_eq_of_not_advance (fun _ _ h => by cases h) hix
        subst this
        exact Acct.SameShape.refl _
    · cases h

/-- A committed transaction preserves `NonceAcctsFixedKey`. -/
theorem execTx_preserves_NonceAcctsFixedKey {slot : Nat} {m : Bytes} {ixs : List Ix}
    {st st' : State} (h : execTx C slot m ixs st = .ok st') (hi : NonceAcctsFixedKey st) :
    NonceAcctsFixedKey st' :=
  hi.of_shape (execFrom_shape h)

/-- If the first `Advance` of `l` has entries `es`, some instruction of `l` is an `Advance`
    with them (`firstAdvance_first` also says it is the first). -/
theorem firstAdvance_spec :
    ∀ {l : List Ix} {es : List Entry}, firstAdvance l = some es →
      ∃ (q : Nat) (vu : Nat), l[q]? = some (Ix.advance vu es)
  | [], _, h => by simp [firstAdvance] at h
  | .advance vu es' :: _, es, h => by
    simp only [firstAdvance, Option.some.injEq] at h
    subst h
    exact ⟨0, vu, rfl⟩
  | .passthrough _ :: rest, es, h => by
    simp only [firstAdvance] at h
    obtain ⟨q, vu, hq⟩ := firstAdvance_spec h
    exact ⟨q + 1, vu, by simpa using hq⟩
  | .other :: rest, es, h => by
    simp only [firstAdvance] at h
    obtain ⟨q, vu, hq⟩ := firstAdvance_spec h
    exact ⟨q + 1, vu, by simpa using hq⟩

/-- If the first `Advance` of `l` has entries `es`, it sits at some index `q` and no
    instruction before `q` is an `Advance`. -/
theorem firstAdvance_first :
    ∀ {l : List Ix} {es : List Entry}, firstAdvance l = some es →
      ∃ (q : Nat) (vu : Nat), l[q]? = some (Ix.advance vu es) ∧
        ∀ r < q, ∀ vu' es', l[r]? ≠ some (Ix.advance vu' es')
  | [], _, h => by simp [firstAdvance] at h
  | .advance vu es' :: _, es, h => by
    simp only [firstAdvance, Option.some.injEq] at h
    subst h
    exact ⟨0, vu, rfl, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
  | .passthrough s :: rest, es, h => by
    simp only [firstAdvance] at h
    obtain ⟨q, vu, hq, hfirst⟩ := firstAdvance_first h
    refine ⟨q + 1, vu, by simpa using hq, fun r hr vu' es' => ?_⟩
    cases r with
    | zero => simp
    | succ r => simpa using hfirst r (by omega) vu' es'
  | .other :: rest, es, h => by
    simp only [firstAdvance] at h
    obtain ⟨q, vu, hq, hfirst⟩ := firstAdvance_first h
    refine ⟨q + 1, vu, by simpa using hq, fun r hr vu' es' => ?_⟩
    cases r with
    | zero => simp
    | succ r => simpa using hfirst r (by omega) vu' es'

/-- What `passthroughAuthorized` checks, as a proposition. -/
theorem passthroughAuthorized_iff {before : List Ix} {signers : List Bytes} :
    passthroughAuthorized before signers = true ↔
      signers ≠ [] ∧ signers.length ≤ maxSigners ∧
        ∃ es, firstAdvance before = some es ∧ ∀ a ∈ signers, ∃ e ∈ es, e.vector = a := by
  unfold passthroughAuthorized
  cases firstAdvance before with
  | none => simp
  | some es => simp [List.all_eq_true, List.any_eq_true, and_assoc]

/-- If no instruction before index `q` is an `Advance`, no instruction of `ixs.take q` is
    one. -/
theorem no_advance_in_take {ixs : List Ix} {q : Nat}
    (h : ∀ r < q, ∀ vu es, ixs[r]? ≠ some (Ix.advance vu es)) :
    ∀ ix ∈ ixs.take q, ∀ vu es, ix ≠ Ix.advance vu es := by
  intro ix hix vu es heq
  subst heq
  obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp hix
  rw [List.getElem?_take] at hr
  split at hr
  · exact h r ‹_› vu es hr
  · cases hr

/-- A committed `Passthrough` names between 1 and 16 signers (`passthrough.rs:84-86, 17-19,
    317-333`). -/
theorem passthrough_signers_bounded {slot : Nat} {m : Bytes} {ixs : List Ix} {st st' : State}
    {p : Nat} {signers : List Bytes}
    (h : execTx C slot m ixs st = .ok st') (hp : ixs[p]? = some (.passthrough signers)) :
    signers ≠ [] ∧ signers.length ≤ maxSigners := by
  obtain ⟨s₀, s₁, -, hpt⟩ := execFrom_ok_at h p _ hp
  simp only [Nat.zero_add, execIx] at hpt
  split at hpt
  · rename_i hauth
    obtain ⟨h₁, h₂, -⟩ := passthroughAuthorized_iff.mp hauth
    exact ⟨h₁, h₂⟩
  · cases hpt

/-- **Before the first `Advance` of a committed transaction there are only `.other`
    instructions.** A `Passthrough` there would find no earlier `Advance` and fail. -/
theorem committed_before_first_advance {slot : Nat} {m : Bytes} {ixs : List Ix}
    {st st' : State} {q : Nat} (h : execTx C slot m ixs st = .ok st')
    (hfirst : ∀ r < q, ∀ vu es, ixs[r]? ≠ some (Ix.advance vu es)) :
    ∀ r < q, ∀ ix, ixs[r]? = some ix → ix = .other := by
  intro r hr ix hix
  cases ix with
  | advance vu es => exact absurd hix (hfirst r hr vu es)
  | other => rfl
  | passthrough s =>
    obtain ⟨s₀, s₁, -, hpt⟩ := execFrom_ok_at h r _ hix
    simp only [Nat.zero_add, execIx] at hpt
    split at hpt
    · rename_i hauth
      obtain ⟨-, -, es, hfa, -⟩ := passthroughAuthorized_iff.mp hauth
      obtain ⟨q', vu, hq'⟩ := firstAdvance_spec hfa
      have hlt : q' < r := by
        have := (List.getElem?_eq_some_iff.mp hq').1
        simp only [List.length_take] at this
        omega
      rw [List.getElem?_take] at hq'
      exact absurd (by simpa [hlt] using hq') (hfirst q' (by omega) vu es)
    · cases hpt

/-- **The first `Advance` of a committed transaction starts from the transaction's starting
    state.** If a transaction commits from `st` and no instruction before index `q` is an
    `Advance`, then the instructions before `q` run from `st` back to `st`, and the instruction
    at `q` succeeds from `st`. -/
theorem execTx_before_first_advance {slot : Nat} {m : Bytes} {ixs : List Ix} {st st' : State}
    {q : Nat} {ix : Ix} (h : execTx C slot m ixs st = .ok st') (hq : ixs[q]? = some ix)
    (hfirst : ∀ r < q, ∀ vu es, ixs[r]? ≠ some (Ix.advance vu es)) :
    execFrom C slot m ixs 0 (ixs.take q) st = .ok st ∧
      ∃ s₁, execIx C slot m ixs q st ix = .ok s₁ := by
  obtain ⟨s₀, s₁, h₀, h₁⟩ := execFrom_ok_at h q ix hq
  have hs₀ : s₀ = st := execFrom_no_advance (no_advance_in_take hfirst) h₀
  subst hs₀
  exact ⟨h₀, s₁, by simpa using h₁⟩

/-- **A `Passthrough` only acts for accounts whose own key verified a signature in the
    transaction's first `Advance`.** If a transaction commits from `st`, then for every account `a` that a
    `Passthrough` at index `p` acts for:
    * the transaction's first `Advance` sits at some index `q < p` (no `Advance` before `q`);
    * it ran no later than its `valid_until`;
    * it lists `a`, and its first entry `e` for `a` satisfies, against `st` itself, the
      conclusion of `advance_signed_by_current_key`: `a` holds a vector account `v` in `st`,
      and `C.verify` accepted `e.sig` under `v`'s scheme and key, over the digest of `a`'s own
      nonce in `st`, or of a nonce account of `a` that in `st` was created before `slot`.

    It is against `st` because the instructions before the first `Advance` leave the state as it
    was (`execTx_before_first_advance`; they are all `.other`, `committed_before_first_advance`).
    What `message` covers is not part of this theorem (see `Model.lean`):
    `Binding.passthrough_requires_signature_raw` restates it for the message the program
    computes from the transaction's bytes. In this model a `Passthrough` moves nothing;
    `Lifecycle.withdraw_requires_signature` and `Lifecycle.close_requires_signature` state it
    where a `Passthrough`'s `Withdraw` or `Close` moves funds. -/
theorem passthrough_requires_signature {slot : Nat} {m : Bytes} {ixs : List Ix}
    {st st' : State} {p : Nat} {signers : List Bytes} {a : Bytes}
    (h : execTx C slot m ixs st = .ok st') (hp : ixs[p]? = some (.passthrough signers))
    (ha : a ∈ signers) :
    ∃ q < p, ∃ vu es, ixs[q]? = some (.advance vu es) ∧
      (∀ r < q, ∀ vu' es', ixs[r]? ≠ some (.advance vu' es')) ∧ slot ≤ vu ∧
      ∃ pre e post, es = pre ++ e :: post ∧ (∀ x ∈ pre, x.vector ≠ a) ∧ e.vector = a ∧
        ∃ v, st.acct a = .vector v ∧
          ((e.nonceAcct = none ∧
              C.verify v.scheme v.key (signed (digestOf C m v.nonce a e.nextKey)) e.sig = true) ∨
           (∃ na n, e.nonceAcct = some na ∧ st.acct na = .nonce n ∧ n.vector = a ∧
              n.created < slot ∧
              C.verify v.scheme v.key
                (signed (digestOf C m (signedNonce C n.nonce v.nonce) a e.nextKey)) e.sig
                = true)) := by
  -- The Passthrough ran, so the first Advance before it lists `a`.
  obtain ⟨s₀, s₁, -, hpt⟩ := execFrom_ok_at h p _ hp
  simp only [Nat.zero_add, execIx] at hpt
  split at hpt
  · rename_i hauth
    obtain ⟨-, -, es, hfirst, hlisted⟩ := passthroughAuthorized_iff.mp hauth
    obtain ⟨q, vu, hq, hbefore⟩ := firstAdvance_first hfirst
    have hqp : q < p := by
      have := (List.getElem?_eq_some_iff.mp hq).1
      simp only [List.length_take] at this
      omega
    have hq' : ixs[q]? = some (.advance vu es) := by
      rw [List.getElem?_take] at hq
      simpa [hqp] using hq
    have hbefore' : ∀ r < q, ∀ vu' es', ixs[r]? ≠ some (.advance vu' es') := by
      intro r hr vu' es'
      have := hbefore r hr vu' es'
      rw [List.getElem?_take] at this
      simpa [show r < p by omega] using this
    -- That Advance ran too, from the transaction's starting state.
    obtain ⟨-, t₁, hadv⟩ := execTx_before_first_advance h hq' hbefore'
    simp only [execIx] at hadv
    obtain ⟨hexp, hsig⟩ := advance_signed_by_current_key hadv (hlisted a ha)
    exact ⟨q, hqp, vu, es, hq', hbefore', hexp, hsig⟩
  · cases hpt

/-! ## Examples

Concrete runs of the model. The first two record limitations the program has too: one-time
keys are only as one-time as the signer keeps them (`Readme.md:125`). The last shows that the
conclusion of `passthrough_requires_signature` is not met by just any signature. -/

namespace Examples

/-- A toy verifier: `leaf :: k` is a valid signature by key `k`, over any message, at XMSS leaf
    `leaf`. The hash is constant. These examples are about which runs the model accepts, not
    about cryptography. -/
private def toy : Crypto where
  hash _ := []
  verify _ k _ sig := sig.drop 1 == k
  leaf sig := (sig.headD 0).toNat

private def addr : Bytes := [1]

/-- Three 41-byte keys, the length of Winternitz and XMSS keys. -/
private def keyA : Bytes := List.replicate 41 1
private def keyB : Bytes := List.replicate 41 2
private def keyC : Bytes := List.replicate 41 3

/-- An account of `scheme` at `addr` with key `k` and XMSS counter `leaf`. -/
private def at_ (scheme : Scheme) (k : Bytes) (leaf : Nat) : State :=
  ⟨fun b => if b = addr then .vector ⟨scheme, [], k, leaf, 0⟩ else .other⟩

/-- An `Advance` of `addr` alone, over its own nonce: key `signer` signs at `leaf` and names
    `next` as the next key. -/
private def step (leaf : UInt8) (signer next : Bytes) (st : State) : Except Err State :=
  advance toy 0 0 [] [⟨addr, none, next, leaf :: signer⟩] st

/-- The key and XMSS counter at `addr` after a run, if the run succeeded. -/
private def keyAndLeaf : Except Err State → Option (Bytes × Nat)
  | .ok st => match st.acct addr with
    | .vector v => some (v.key, v.nextLeaf)
    | _ => none
  | .error _ => none

/-- Control: Winternitz refuses the key that just signed as its next key. -/
example : keyAndLeaf (step 0 keyA keyA (at_ .winternitz keyA 0)) = none := by decide

/-- **Winternitz A → B → A is accepted, and A signs again** (`Readme.md:125`,
    `tests/winternitz.rs:254-282`). A names B, B names A, and A, which has signed once already,
    signs a second time. The model, like the program, compares the next key only with the
    current one. -/
example : keyAndLeaf (step 0 keyA keyB (at_ .winternitz keyA 0) >>= step 0 keyB keyA) =
    some (keyA, 0) := by decide

/-- …and A's second signature, naming C, is accepted. -/
example : keyAndLeaf (step 0 keyA keyB (at_ .winternitz keyA 0) >>= step 0 keyB keyA >>=
    step 0 keyA keyC) = some (keyC, 0) := by decide

/-- Control: after leaf 0 of an XMSS key signs and the key is kept, leaf 0 is refused. -/
example : keyAndLeaf (step 0 keyA keyA (at_ .xmss keyA 0) >>= step 0 keyA keyA) = none := by
  decide

/-- **XMSS rotating back to an old key reopens its leaves** (`Readme.md:125`,
    `tests/xmss.rs:309-341`). A signs leaf 0 naming B, B signs leaf 0 naming A, and leaf 0 of
    A signs again, keeping A: the counter is past it only now. -/
example : keyAndLeaf (step 0 keyA keyB (at_ .xmss keyA 0) >>= step 0 keyB keyA >>=
    step 0 keyA keyA) = some (keyA, 1) := by decide

/-- …after which leaf 0 of A is refused again (`tests/xmss.rs:334-340`). -/
example : keyAndLeaf (step 0 keyA keyB (at_ .xmss keyA 0) >>= step 0 keyB keyA >>=
    step 0 keyA keyA >>= step 0 keyA keyA) = none := by decide

/-- The same inside one `Advance` that lists the account three times (`advance.rs:39-40`):
    leaf 0 of A signs two digests in one `Advance`, once A is rotated away and back. -/
example : keyAndLeaf (advance toy 0 0 []
    [⟨addr, none, keyB, 0 :: keyA⟩, ⟨addr, none, keyA, 0 :: keyB⟩, ⟨addr, none, keyA, 0 :: keyA⟩]
    (at_ .xmss keyA 0)) = some (keyA, 1) := by decide

/-- A verifier that accepts only signatures by the key `[2]`, whatever the message. -/
private def attackerOnly : Crypto where
  hash _ := []
  verify _ k _ _ := k == [2]
  leaf _ := 0

/-- An Ed25519 account at `addr` whose key is `[1]`. -/
private def victim : State := at_ .ed25519 [1] 0

/-- A transaction acting for the victim's account fails: its key never verifies. -/
example : (execTx attackerOnly 0 [] [.advance 0 [⟨addr, none, [], [7]⟩], .passthrough [addr]]
    victim).isOk = false := by decide

/-- **The conclusion of `passthrough_requires_signature` is not met by just any signature.**
    It names the key the account holds in the starting state, so with a verifier that accepts
    only another key it fails, for every message, slot and entry. (In an earlier draft the
    conclusion quantified over states, and any key that signed met it.) -/
example (m : Bytes) (slot : Nat) (e : Entry) : ¬ ∃ v, victim.acct addr = .vector v ∧
    ((e.nonceAcct = none ∧ attackerOnly.verify v.scheme v.key
        (signed (digestOf attackerOnly m v.nonce addr e.nextKey)) e.sig = true) ∨
     (∃ na n, e.nonceAcct = some na ∧ victim.acct na = .nonce n ∧ n.vector = addr ∧
        n.created < slot ∧ attackerOnly.verify v.scheme v.key
          (signed (digestOf attackerOnly m (signedNonce attackerOnly n.nonce v.nonce) addr
            e.nextKey)) e.sig = true)) := by
  rintro ⟨v, hv, h⟩
  simp [victim, at_] at hv
  subst hv
  rcases h with ⟨_, h⟩ | ⟨_, _, _, _, _, _, h⟩
  · exact Bool.false_ne_true h
  · exact Bool.false_ne_true h

/-- Contrast: an earlier draft's form of that conclusion, which picked its own state `t`,
    account `v` and nonce, holds in the same setting: a made-up state holding the attacker's key meets
    it. -/
example : ∃ (t : State) (v : VectorAcct) (nonce : Bytes), t.acct addr = .vector v ∧
    attackerOnly.verify v.scheme v.key (signed (digestOf attackerOnly [] nonce addr [])) [7]
      = true :=
  ⟨at_ .ed25519 [2] 0, ⟨.ed25519, [], [2], 0, 0⟩, [], by simp [at_], by decide⟩

end Examples

end VectorModel

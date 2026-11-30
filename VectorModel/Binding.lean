/-
  VectorModel.Binding: the message the program computes, inside the model's run of a
  transaction, and what a signature over it binds.

  Rust paths are as in `Model.lean`: handlers in `programs/vector/src/instructions/`, other
  `.rs` files in `programs/vector/src/`, and `Readme.md` and `crates/` relative to the
  repository root of Blueshift's Vector at f806f6c.

  `Model.lean`'s `execTx` takes the first `Advance`'s message as a parameter, so
  `Theorems.lean`'s `passthrough_requires_signature` holds for every message. `Sysvar.lean`
  computes the message from a transaction's bytes (`advanceMessage`, `advance.rs:107, 144-166`)
  and proves those bytes, and that message under `NoCollisionOn`, determine the transaction
  (`preimage_eq_iff`, `advanceMessage_eq_iff`). This file puts the two together.

  * `execRaw`: a transaction given as its instructions (`Sysvar.Instr`: program id, accounts with
    their flags, data) and its fee payer. The model reads each instruction with `Sysvar.toIx` over
    the starting accounts and runs `execTx` with the message the program computes for the first
    `Advance`: `advanceMessage` of the instructions before it, it, and those after it.
  * `passthrough_requires_signature_raw`: `passthrough_requires_signature` for that message.
  * `signed_digest_fixes_transaction`: if a verification the program made, over the digest of
    `advanceMessage` of some bytes, is no forgery against a holder who signed the transactions
    `T` (its message is one they signed), then with `NoCollisionOn` over the inputs involved
    those bytes agree with one of `T` on everything the instructions sysvar holds
    (`EqExceptCut`), and the digest's nonce, address and next key are that one's.
  * `passthrough_binds_transaction`: the two together, the program's central claim
    (`advance.rs:15-24`, `passthrough.rs:32-36`, `Readme.md:218-220, 340`) as a statement about
    the model. In a transaction that commits, every account a `Passthrough` at index `p` acts for
    had a signature verified, under the key it held at the start, over the first `Advance`'s
    digest; and if that one verification is no forgery against a holder who signed the
    transactions `T`, the landed transaction agrees with one of them on `EqExceptCut`, so the
    instruction at `p`, with the flags its transaction gives it, is the one at `p` in that
    transaction of `T`.

  What it does not do:
  * Every other `Advance` of the transaction still runs with the first one's message
    (`Model.lean`'s header); only the first is bound here, the one `Passthrough` relies on
    (`passthrough.rs:146-153`).
  * Decoding reads the accounts once, from the starting state. That gives the same instructions
    as decoding each one in the state it runs in, since no instruction changes an account's kind
    or scheme (`execFrom_shape`), but that agreement is not proven here.
  * That the runtime's instructions sysvar is `sysvar` of the `promote`d instructions is taken
    from the SDK, with the caveat `Sysvar.lean`'s header gives for reserved accounts and called
    programs.
  * What the sysvar does not hold is not bound: the fee payer when no instruction lists it
    (`preimage_feePayer_unlisted`), the transaction's compute-budget limits and priority fee,
    its recent blockhash, its signatures, and the other signers' next keys and signatures inside
    the `Advance`'s data.
  * No-forgery is a hypothesis about the one verification, as in `Bridge.lean`'s
    `RunSignedOnly`; it is never derived.
-/
import VectorModel.Sysvar
import VectorModel.Theorems
import VectorModel.Bridge

namespace VectorModel.Binding

open Sysvar

/-! ## Running a transaction from its bytes -/

/-- The index of the first `Advance` in a list of instructions. -/
def firstAdvanceIdx : List Ix → Option Nat
  | [] => none
  | .advance _ _ :: _ => some 0
  | _ :: rest => (firstAdvanceIdx rest).map (· + 1)

/-- The message the program computes for the first `Advance` of the transaction `raw` paid by
    `fp`, `ixs` being the model's reading of `raw`: `advanceMessage` of the instructions before
    it, it, and the instructions after it (`advance.rs:107, 144-166`). Empty when there is no
    `Advance`, where no theorem needs it. -/
def txMessage (C : Crypto) (fp : Option Bytes) (raw : List Instr) (ixs : List Ix) : Bytes :=
  match firstAdvanceIdx ixs with
  | some q =>
    match raw[q]? with
    | some adv => advanceMessage C fp (raw.take q) adv (raw.drop (q + 1))
    | none => []
  | none => []

/-- **A transaction run from its bytes.** The model reads every instruction of `raw` with
    `toIx` over the starting accounts `st` (`none`, bytes the program rejects before acting,
    fails the transaction), and runs `execTx` with the message the program computes for the
    first `Advance` (`txMessage`). -/
def execRaw (C : Crypto) (slot : Nat) (fp : Option Bytes) (raw : List Instr) (st : State) :
    Except Err State :=
  match raw.mapM (toIx st) with
  | some ixs => execTx C slot (txMessage C fp raw ixs) ixs st
  | none => .error .invalidData

/-- A transaction a key holder signed, for one entry of its first `Advance`: the transaction (fee
    payer and instructions around that `Advance`) and the nonce or signed nonce, address and next
    key the entry's digest adds (`scheme.rs:155`). -/
structure SignedTx where
  fp : Option Bytes
  pre : List Instr
  adv : Instr
  post : List Instr
  over : Bytes
  addr : Bytes
  nextKey : Bytes

/-- The bytes a `SignedTx`'s digest hashes: its message, then `over ‖ addr ‖ next key`. -/
def SignedTx.input (C : Crypto) (t : SignedTx) : Bytes :=
  advanceMessage C t.fp t.pre t.adv t.post ++ t.over ++ t.addr ++ t.nextKey

/-- The bytes its message hashes (`preimage`). -/
def SignedTx.bytes (t : SignedTx) : Bytes := preimage t.fp t.pre t.adv t.post

section Facts

variable {C : Crypto}

/-- What a successful `mapM` in `Option` gives at each index. -/
theorem mapM_some_getElem? {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ i : Nat, l'[i]? = l[i]?.bind f
  | [], l', h, i => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    simp
  | x :: xs, l', h, i => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some ys =>
        simp only [hx, hxs, Option.bind_eq_bind, Option.bind_some, pure,
          Option.some.injEq] at h
        subst h
        cases i with
        | zero => simp [hx]
        | succ i => simpa using mapM_some_getElem? hxs i

/-- The first `Advance` of `ixs` sits at index `q` when `ixs[q]` is an `Advance` and nothing
    before `q` is one. -/
theorem firstAdvanceIdx_eq : ∀ {ixs : List Ix} {q vu : Nat} {es : List Entry},
    ixs[q]? = some (.advance vu es) →
    (∀ r < q, ∀ vu' es', ixs[r]? ≠ some (.advance vu' es')) → firstAdvanceIdx ixs = some q
  | [], _, _, _, h, _ => by simp at h
  | .advance vu' es' :: rest, q, vu, es, h, hfirst => by
    cases q with
    | zero => rfl
    | succ q => exact absurd rfl (hfirst 0 (Nat.succ_pos q) vu' es')
  | .passthrough s :: rest, q, vu, es, h, hfirst => by
    cases q with
    | zero => simp at h
    | succ q =>
      have ih := firstAdvanceIdx_eq (ixs := rest) (q := q) (by simpa using h)
        (fun r hr vu' es' => by simpa using hfirst (r + 1) (by omega) vu' es')
      simp [firstAdvanceIdx, ih]
  | .other :: rest, q, vu, es, h, hfirst => by
    cases q with
    | zero => simp at h
    | succ q =>
      have ih := firstAdvanceIdx_eq (ixs := rest) (q := q) (by simpa using h)
        (fun r hr vu' es' => by simpa using hfirst (r + 1) (by omega) vu' es')
      simp [firstAdvanceIdx, ih]

/-- An instruction the model reads as an `Advance` is the Vector program's, and its data holds at
    least the discriminator and `valid_until` (`lib.rs:35-37`, `advance.rs:97-100`). -/
theorem toIx_advance {st : State} {ix : Instr} {vu : Nat} {es : List Entry}
    (h : toIx st ix = some (.advance vu es)) :
    ix.programId = vectorProgram ∧ 1 + validUntilLen ≤ ix.data.length := by
  unfold toIx at h
  split at h
  · simp at h
  · rename_i hp
    refine ⟨Decidable.of_not_not hp, ?_⟩
    split at h
    · rename_i rest hd
      dsimp only at h
      split at h
      · simp at h
      · rename_i hc
        have hlen : ¬ rest.length < validUntilLen := fun h' => hc (Or.inr h')
        rw [hd]
        simp only [List.length_cons]
        omega
    · simp at h
    · simp at h
    · split at h <;> simp at h
    · simp at h

/-- The transaction around its instruction at `q`. -/
theorem take_append_drop_of_getElem? {raw : List Instr} {q : Nat} {adv : Instr}
    (h : raw[q]? = some adv) : raw.take q ++ adv :: raw.drop (q + 1) = raw := by
  obtain ⟨hq, hget⟩ := List.getElem?_eq_some_iff.mp h
  rw [← hget, ← List.drop_eq_getElem_cons hq, List.take_append_drop]

/-- **A `Passthrough` acts only for accounts whose key verified a signature over the first
    `Advance`'s digest, for the message the program computes from the bytes.** If the transaction
    `raw`, paid by `fp`, commits from `st` (`execRaw`), and its instruction at index `p` is read
    as a `Passthrough` acting for `a`, then the first instruction read as an `Advance` sits at
    some index `q < p` (`adv`, with `valid_until` `vu ≥ slot` and entries `es`), and the first
    entry `e` of `es` for `a` satisfies, against `st`: `a` holds a vector account `v`, and
    `C.verify` accepted `e.sig` under `v`'s scheme and key over `signed` of
    `SHA256(advanceMessage C fp (raw.take q) adv (raw.drop (q + 1)) ‖ over ‖ a ‖ e.nextKey)`,
    with `over` `a`'s own nonce in `st`, or the signed nonce of a nonce account of `a` that in
    `st` was created before `slot`. That message is the SHA-256 of the transaction's
    instructions sysvar with the `Advance`'s next keys and signatures cut out
    (`Sysvar.preimage_eq`). -/
theorem passthrough_requires_signature_raw {slot : Nat} {fp : Option Bytes} {raw : List Instr}
    {st st' : State} {p : Nat} {pt : Instr} {signers : List Bytes} {a : Bytes}
    (h : execRaw C slot fp raw st = .ok st') (hp : raw[p]? = some pt)
    (hpt : toIx st pt = some (.passthrough signers)) (ha : a ∈ signers) :
    ∃ q < p, ∃ adv vu es, raw[q]? = some adv ∧ toIx st adv = some (.advance vu es) ∧
      (∀ r < q, ∀ ix, raw[r]? = some ix → ∀ vu' es', toIx st ix ≠ some (.advance vu' es')) ∧
      slot ≤ vu ∧
      ∃ pre e post, es = pre ++ e :: post ∧ (∀ x ∈ pre, x.vector ≠ a) ∧ e.vector = a ∧
        ∃ v, st.acct a = .vector v ∧
          ((e.nonceAcct = none ∧
              C.verify v.scheme v.key
                (signed (digestOf C (advanceMessage C fp (raw.take q) adv (raw.drop (q + 1)))
                  v.nonce a e.nextKey)) e.sig = true) ∨
           (∃ na n, e.nonceAcct = some na ∧ st.acct na = .nonce n ∧ n.vector = a ∧
              n.created < slot ∧
              C.verify v.scheme v.key
                (signed (digestOf C (advanceMessage C fp (raw.take q) adv (raw.drop (q + 1)))
                  (signedNonce C n.nonce v.nonce) a e.nextKey)) e.sig = true)) := by
  unfold execRaw at h
  split at h
  · rename_i ixs hmap
    have hget := mapM_some_getElem? hmap
    have hixp : ixs[p]? = some (.passthrough signers) := by rw [hget p, hp]; exact hpt
    obtain ⟨q, hqp, vu, es, hq, hbefore, hexp, hsig⟩ := passthrough_requires_signature h hixp ha
    have hq' := hget q
    rw [hq] at hq'
    cases hraw : raw[q]? with
    | none => rw [hraw] at hq'; cases hq'
    | some adv =>
      rw [hraw] at hq'
      have hadv : toIx st adv = some (.advance vu es) := hq'.symm
      have hmsg : txMessage C fp raw ixs = advanceMessage C fp (raw.take q) adv (raw.drop (q + 1)) := by
        unfold txMessage
        rw [firstAdvanceIdx_eq hq hbefore]
        simp only [hraw]
      rw [hmsg] at hsig
      refine ⟨q, hqp, adv, vu, es, hraw, hadv, fun r hr ix hix vu' es' heq => ?_, hexp, hsig⟩
      have hr' := hget r
      rw [hix] at hr'
      exact hbefore r hr vu' es' (by rw [hr']; exact heq)
  · cases h

/-- **A logged verification over a transaction's digest fixes the transaction.** Take a
    well-formed transaction `pre ++ adv :: post` paid by `fp` (`WellFormed`, and `adv`'s data
    holding its discriminator and `valid_until`), and the digest
    `SHA256(advanceMessage C fp pre adv post ‖ over ‖ a ‖ nk)`. Let the holder of a key have
    signed the transactions `T`, each well formed, with `over` and address of the lengths of
    `over` and `a`. If a verification under that key over `signed` of the digest is no forgery
    (`hlog`: its message is one the holder signed) and `NoCollisionOn` holds over the digest's
    input, the transaction's preimage, and `T`'s inputs and preimages, then some `t ∈ T` has the
    same `over`, address and next key, and agrees with the transaction on everything the
    instructions sysvar holds but the `Advance`'s next keys and signatures (`EqExceptCut`). -/
theorem signed_digest_fixes_transaction (hH : ∀ x, (C.hash x).length = 32)
    {fp : Option Bytes} {pre post : List Instr} {adv : Instr}
    (hw : WellFormed (pre ++ adv :: post)) (h9 : 1 + validUntilLen ≤ adv.data.length)
    {over a nk : Bytes} {T : List SignedTx}
    (hT : ∀ t ∈ T, WellFormed (t.pre ++ t.adv :: t.post) ∧
      1 + validUntilLen ≤ t.adv.data.length ∧ t.over.length = over.length ∧
      t.addr.length = a.length)
    (hlog : signed (digestOf C (advanceMessage C fp pre adv post) over a nk) ∈
      signedLog C (T.map (SignedTx.input C)))
    (hnc : NoCollisionOn C.hash ((advanceMessage C fp pre adv post ++ over ++ a ++ nk) ::
      preimage fp pre adv post :: (T.map (SignedTx.input C) ++ T.map SignedTx.bytes))) :
    ∃ t ∈ T, t.over = over ∧ t.addr = a ∧ t.nextKey = nk ∧
      EqExceptCut t.fp t.pre t.adv t.post fp pre adv post := by
  have hmem := signed_input_mem hlog (hnc.mono fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))
  obtain ⟨t, ht, hte⟩ := List.mem_map.mp hmem
  obtain ⟨hwt, h9t, hnt, hat⟩ := hT t ht
  refine ⟨t, ht, ?_⟩
  unfold SignedTx.input at hte
  simp only [List.append_assoc] at hte
  obtain ⟨hm, hte⟩ := List.append_inj hte (by simp only [advanceMessage, hH])
  obtain ⟨hn, hte⟩ := List.append_inj hte hnt
  obtain ⟨ha, hk⟩ := List.append_inj hte hat
  refine ⟨hn, ha, hk, advanceMessage_inj C hwt hw h9t h9 ?_ hm⟩
  refine hnc.mono fun x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map_of_mem ht)))
  · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- **A relayer cannot change a transaction a `Passthrough` acts in** (`Readme.md:218-220, 340`;
    `advance.rs:15-24`; `passthrough.rs:32-36`). Let the well-formed transaction `raw`, paid by
    `fp`, commit from `st` (`execRaw`), with its instruction at index `p` read as a `Passthrough`
    acting for `a`. Then the first `Advance` sits at an index `q < p` (`adv`), `a` holds a vector
    account `v` in `st`, and its first entry `e` in that `Advance` had `C.verify` accept `e.sig`,
    under `v`'s scheme and key, over `signed` of
    `SHA256(advanceMessage C fp (raw.take q) adv (raw.drop (q + 1)) ‖ over ‖ a ‖ e.nextKey)`,
    `over` being `a`'s own nonce or the signed nonce of one of its nonce accounts
    (`passthrough_requires_signature_raw`). And for every list `T` of transactions the holder of
    `v`'s key signed (well formed, `over` and address of those lengths): if that verification is
    no forgery against them (its message is one they signed) and `NoCollisionOn` holds over the
    digest's input, the transaction's preimage, and `T`'s inputs and preimages, then some `t ∈ T`
    was signed over that same `over`, for `a` and `e.nextKey`, agrees with `raw` on everything the
    instructions sysvar holds but the `Advance`'s next keys and signatures (`EqExceptCut`), and in
    particular holds at index `p` the same instruction with the same flags: the `Passthrough`
    that ran is one the holder signed, byte for byte. -/
theorem passthrough_binds_transaction (hH : ∀ x, (C.hash x).length = 32) {slot : Nat}
    {fp : Option Bytes} {raw : List Instr} {st st' : State} {p : Nat} {pt : Instr}
    {signers : List Bytes} {a : Bytes} (hwf : WellFormed raw)
    (h : execRaw C slot fp raw st = .ok st') (hp : raw[p]? = some pt)
    (hpt : toIx st pt = some (.passthrough signers)) (ha : a ∈ signers) :
    ∃ q < p, ∃ adv, raw[q]? = some adv ∧ ∃ v, st.acct a = .vector v ∧ ∃ (e : Entry) (over : Bytes),
      e.vector = a ∧
      ((e.nonceAcct = none ∧ over = v.nonce) ∨
        (∃ na n, e.nonceAcct = some na ∧ st.acct na = .nonce n ∧ n.vector = a ∧
          n.created < slot ∧ over = signedNonce C n.nonce v.nonce)) ∧
      C.verify v.scheme v.key
        (signed (digestOf C (advanceMessage C fp (raw.take q) adv (raw.drop (q + 1))) over a
          e.nextKey)) e.sig = true ∧
      ∀ T : List SignedTx,
        (∀ t ∈ T, WellFormed (t.pre ++ t.adv :: t.post) ∧
          1 + validUntilLen ≤ t.adv.data.length ∧ t.over.length = over.length ∧
          t.addr.length = a.length) →
        signed (digestOf C (advanceMessage C fp (raw.take q) adv (raw.drop (q + 1))) over a
          e.nextKey) ∈ signedLog C (T.map (SignedTx.input C)) →
        NoCollisionOn C.hash
          ((advanceMessage C fp (raw.take q) adv (raw.drop (q + 1)) ++ over ++ a ++ e.nextKey) ::
            preimage fp (raw.take q) adv (raw.drop (q + 1)) ::
              (T.map (SignedTx.input C) ++ T.map SignedTx.bytes)) →
        ∃ t ∈ T, t.over = over ∧ t.addr = a ∧ t.nextKey = e.nextKey ∧
          EqExceptCut t.fp t.pre t.adv t.post fp (raw.take q) adv (raw.drop (q + 1)) ∧
          (promote t.fp (t.pre ++ t.adv :: t.post))[p]? = (promote fp raw)[p]? := by
  obtain ⟨q, hqp, adv, vu, es, hq, hadv, -, -, pre, e, post, -, -, hea, v, hv, hsig⟩ :=
    passthrough_requires_signature_raw h hp hpt ha
  have hsplit := take_append_drop_of_getElem? hq
  have hw : WellFormed (raw.take q ++ adv :: raw.drop (q + 1)) := by rw [hsplit]; exact hwf
  have h9 := (toIx_advance hadv).2
  have hqlen : (raw.take q).length = q := by
    have := (List.getElem?_eq_some_iff.mp hq).1
    simp only [List.length_take]
    omega
  have tail : ∀ over, C.verify v.scheme v.key
      (signed (digestOf C (advanceMessage C fp (raw.take q) adv (raw.drop (q + 1))) over a
        e.nextKey)) e.sig = true →
      ∀ T : List SignedTx,
        (∀ t ∈ T, WellFormed (t.pre ++ t.adv :: t.post) ∧
          1 + validUntilLen ≤ t.adv.data.length ∧ t.over.length = over.length ∧
          t.addr.length = a.length) →
        signed (digestOf C (advanceMessage C fp (raw.take q) adv (raw.drop (q + 1))) over a
          e.nextKey) ∈ signedLog C (T.map (SignedTx.input C)) →
        NoCollisionOn C.hash
          ((advanceMessage C fp (raw.take q) adv (raw.drop (q + 1)) ++ over ++ a ++ e.nextKey) ::
            preimage fp (raw.take q) adv (raw.drop (q + 1)) ::
              (T.map (SignedTx.input C) ++ T.map SignedTx.bytes)) →
        ∃ t ∈ T, t.over = over ∧ t.addr = a ∧ t.nextKey = e.nextKey ∧
          EqExceptCut t.fp t.pre t.adv t.post fp (raw.take q) adv (raw.drop (q + 1)) ∧
          (promote t.fp (t.pre ++ t.adv :: t.post))[p]? = (promote fp raw)[p]? := by
    intro over _ T hT hlog hnc
    obtain ⟨t, ht, hto, hta, htk, heq⟩ := signed_digest_fixes_transaction hH hw h9 hT hlog hnc
    refine ⟨t, ht, hto, hta, htk, heq, ?_⟩
    have hne : p ≠ t.pre.length := by rw [heq.index, hqlen]; omega
    rw [heq.getElem?_eq hne, hsplit]
  rcases hsig with ⟨hno, hver⟩ | ⟨na, n, hna, hn, hnv, hcr, hver⟩
  · exact ⟨q, hqp, adv, hq, v, hv, e, v.nonce, hea, .inl ⟨hno, rfl⟩, hver, tail _ hver⟩
  · exact ⟨q, hqp, adv, hq, v, hv, e, signedNonce C n.nonce v.nonce, hea,
      .inr ⟨na, n, hna, hn, hnv, hcr, rfl⟩, hver, tail _ hver⟩

end Facts

end VectorModel.Binding

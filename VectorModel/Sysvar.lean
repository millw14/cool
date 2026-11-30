/-
  VectorModel.Sysvar: the bytes behind `message`.

  `Model.lean` takes an `Advance`'s `message` as given. This file computes it the way
  Vector's Rust SDK does (`advance_message`, `crates/core/src/digest.rs:47-108`). The program
  recomputes it on chain (`message`, `programs/vector/src/instructions/advance.rs:146-166`)
  from the instructions sysvar the runtime writes, cutting at the end of its own data, which
  `preimage_eq` shows is where `preimage` cuts. What is taken from the SDK and the runtime's
  crates, not proven:

  1. `promote`: every account gets the flags the SDK's `promote_to_message_flags` gives it
     (`digest.rs:14-36`): signer (writable) if any instruction lists it so, and the fee payer
     both. The runtime instead writes each account's message-level flags (solana-svm 4.3.0
     `src/account_loader.rs:654-684`), which also clear the writable flag of reserved account
     keys (sysvars, the instructions sysvar among them, and builtin programs) and of programs the
     transaction calls (solana-message 4.6.0 `src/sanitized.rs:38-48`,
     `src/versions/v1/cached.rs:18-30`). For a transaction that lists such an account as
     writable the two differ. The theorems below hold for any instructions with any flags: for
     the bytes on chain, take the landed instructions with each account meta carrying the
     runtime's flags for that account, which `promote` leaves as they are.
  2. `sysvar`: the instructions, serialized as the instructions sysvar holds them
     (`construct_instructions_data`, read in solana-instructions-sysvar 3.0.1,
     `src/lib.rs:72-78,115-145`), with the footer set to the `Advance`'s index. Version 4.0.0,
     which solana-svm 4.3.0 uses (`Cargo.toml:211-212`), writes the same bytes, but refuses an
     instruction offset of 2¹⁶ or more where 3.0.1 wraps it (4.0.0 `src/lib.rs:134-135`, 3.0.1
     `src/lib.rs:124`).
  3. `preimage`, `advanceMessage`: that buffer without the `Advance`'s next keys and
     signatures, hashed. Its discriminator and `valid_until` stay in.

  What is proven about these bytes:
  * `preimage_eq`: the cut keeps every byte but the `Advance`'s next keys and signatures, and
    `preimage_ignores_cut`: of those, only how many there are matters.
  * `preimage_covers`: every other instruction is among the hashed bytes, whole.
  * `preimage_eq_iff`: two well-formed transactions (`WellFormed`: 32-byte addresses, and
    every count and length the sysvar writes as a u16 exact) have the same hashed bytes
    exactly when they agree on everything the instructions sysvar holds but the executing
    `Advance`'s next keys and signatures (`EqExceptCut`): every instruction, with the flags its
    transaction gives each account, and the `Advance`'s index, discriminator and
    `valid_until`. Free in the bytes: the fee payer, when no instruction lists it
    (`preimage_feePayer_unlisted`); the flags each instruction lists, where the flags they lead
    to agree; everything outside the sysvar (the transaction's compute-budget limits and
    priority fee, `Readme.md:27`, its recent blockhash, its signatures); and inside the
    `Advance`'s data, every signer's next key and signature, so one signer's digest leaves the
    other signers' next keys free (`Readme.md:134`).
  * `advanceMessage_eq_iff`, `advanceMessage_fixes_others`, `advanceMessage_fixes_toIx`: the
    same for the message, when SHA-256 has no collision between the two transactions' hashed
    bytes (`NoCollisionOn`). `digestOf_fixes_transaction`: the same from one signer's digest,
    which also fixes that signer's nonce, address and next key.
  * `preimageRead_eq`: reading the `Advance`'s offset back from the u16 table, as
    `digest.rs:98-99` does, hashes the same bytes when the sysvar is at most 64 KiB, so
    `preimageRead_eq_iff` holds of those bytes too. (Weaker would do: only the `Advance`'s start
    offset must be below 2¹⁶, which every sysvar solana-instructions-sysvar 4.0.0 writes meets.)
  * `promote_feePayer_unlisted`, `preimage_feePayer_unlisted`,
    `advanceMessage_feePayer_unlisted`: a fee payer that no instruction lists changes none of
    the bytes, so resubmitting the same instructions under another such fee payer gives the same
    message.

  This file does not connect `advanceMessage` to `execTx`, whose `message` is a parameter:
  the theorems here are about the bytes and their hash. `VectorModel/Binding.lean` does
  (`execRaw`, `passthrough_binds_transaction`).

  `VectorFixtures.lean` checks these definitions against Blueshift's `fixtures/vectors.json`:
  one transaction and one-signer variants of it. For that, this file also has hex and base58,
  the SDK's instruction builders (`crates/core/src/instructions.rs`), how the program reads an
  instruction into the model's `Ix`, program-derived addresses, and the XMSS leaf a signature
  names.
-/
import VectorModel.Model
import VectorModel.Chain

namespace VectorModel.Sysvar

/-! ## Encodings -/

/-- `n` as `k` little-endian bytes, wrapping as Rust's `as u16` and `to_le_bytes` do. -/
def le (k n : Nat) : Bytes := (List.range k).map fun i => (n / 256 ^ i).toUInt8

@[simp] theorem length_le (k n : Nat) : (le k n).length = k := by simp [le]

/-- A little-endian number. -/
def leNat (b : Bytes) : Nat := b.foldr (fun x acc => x.toNat + 256 * acc) 0

/-- The value of a hex digit. -/
def hexDigit (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)          -- 0-9
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 87)    -- a-f
  else if 65 ≤ n ∧ n ≤ 70 then some (n - 55)     -- A-F
  else none

/-- Bytes from hex, two digits each. -/
def ofHex (s : String) : Option Bytes := go s.toList []
where
  go : List Char → Bytes → Option Bytes
    | [], acc => some acc.reverse
    | a :: b :: rest, acc => do go rest ((16 * (← hexDigit a) + (← hexDigit b)).toUInt8 :: acc)
    | [_], _ => none

/-- Lowercase hex. -/
def toHex (b : Bytes) : String :=
  String.ofList (b.flatMap fun x => [digit (x.toNat / 16), digit (x.toNat % 16)])
where
  digit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'

/-- Bitcoin's base58 alphabet, which Solana addresses are written in. -/
def base58Alphabet : List Char :=
  "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList

/-- `n` in big-endian bytes, as few as it takes (none for 0). -/
def beBytes (n : Nat) : Bytes :=
  if _h : n = 0 then [] else beBytes (n / 256) ++ [(n % 256).toUInt8]
termination_by n
decreasing_by omega

/-- Bytes from base58: each leading `1` is a zero byte, the rest is one big-endian number. -/
def ofBase58 (s : String) : Option Bytes := do
  let cs := s.toList
  let n ← cs.foldlM (fun acc c => (58 * acc + ·) <$> base58Alphabet.idxOf? c) 0
  pure (List.replicate (cs.takeWhile (· == '1')).length 0 ++ beBytes n)

/-- A Solana address: base58 of exactly 32 bytes. -/
def address (s : String) : Option Bytes := do
  let b ← ofBase58 s
  if b.length = 32 then some b else none

/-! ## Instructions (`solana-instruction`) -/

/-- One account of an instruction (`AccountMeta`). -/
structure Meta where
  pubkey : Bytes
  isSigner : Bool
  isWritable : Bool
  deriving DecidableEq, Repr

/-- `AccountMeta::new`: a writable account. -/
def Meta.new (pubkey : Bytes) (isSigner : Bool) : Meta := ⟨pubkey, isSigner, true⟩

/-- `AccountMeta::new_readonly`. -/
def Meta.readonly (pubkey : Bytes) (isSigner : Bool) : Meta := ⟨pubkey, isSigner, false⟩

/-- One instruction (`Instruction`): the program it calls, its accounts, its data. -/
structure Instr where
  programId : Bytes
  accounts : List Meta
  data : Bytes
  deriving DecidableEq, Repr

/-- The Vector program (`declare_id!` in `programs/vector/src/lib.rs`). -/
def vectorProgram : Bytes := (address "vectorcLBXJ2TuoKuUygkEi6FWqvBnbHDEDWoYamfjV").getD []

/-- The instructions sysvar. -/
def instructionsSysvar : Bytes := (address "Sysvar1nstructions1111111111111111111111111").getD []

/-- `VALID_UNTIL_LEN`: `valid_until` is a slot, u64 LE. -/
def validUntilLen : Nat := 8

/-- `NEVER_EXPIRES`, `u64::MAX`: a `valid_until` that never expires. -/
def neverExpires : Nat := 2 ^ 64 - 1

/-- Each scheme's signature length, `size_of::<Signature>()` for its `SigningScheme`
    (`programs/vector/src/schemes/*.rs`; the external crates' sizes as the Readme gives
    them: Falcon-512's zero-padded wire format, ML-DSA-44, one-time Winternitz, and
    height-8 XMSS). -/
def sigLen : Scheme → Nat
  | .ed25519 => 64 | .eip191 => 65 | .secp256k1 => 64 | .falcon512 => 666
  | .mldsa44 => 2420 | .winternitz => 849 | .xmss => 1037

/-- The XMSS leaf a signature names, as `programs/vector/src/schemes/xmss.rs:39,50-51` reads
    it with `Signature::leaf`: its first 4 bytes, a big-endian u32 (solana-xmss 0.1.0, the
    version Vector's `Cargo.lock` pins, `src/lib.rs:104-106` with `SALT = 4` at `:28`).
    Blueshift's tests read it so too (`tests/xmss.rs:388-391`). -/
def xmssLeaf (sig : Bytes) : Nat := (sig.take 4).foldl (fun acc x => 256 * acc + x.toNat) 0

/-! ## The SDK's instruction builders (`crates/core/src/instructions.rs`) -/

/-- `create_multi_advance_instruction`: each signer's vector, then its nonce account if it
    signs over one, both writable; then the instructions sysvar. Data:
    `[0, valid_until (u64 LE), {next_key, signature}...]`. -/
def advanceIx (validUntil : Nat) (es : List Entry) : Instr where
  programId := vectorProgram
  accounts :=
    es.flatMap (fun e => Meta.new e.vector false :: e.nonceAcct.toList.map (Meta.new · false)) ++
      [Meta.readonly instructionsSysvar false]
  data := 0 :: le validUntilLen validUntil ++ es.flatMap fun e => e.nextKey ++ e.sig

/-- `create_withdraw_subinstruction`: move `lamports` from `vector` to `receiver`, run inside
    a `Passthrough`. Data: `[3, lamports (u64 LE)]`. -/
def withdrawIx (vector receiver : Bytes) (lamports : Nat) : Instr where
  programId := vectorProgram
  accounts := [Meta.new vector false, Meta.new receiver false]
  data := 3 :: le 8 lamports

/-- `create_multi_passthrough_instruction`, every signer acting as its vector account: the
    instructions sysvar, the signers, then each instruction's program and accounts, with no
    signer marked as signing, since the program signs for them. Data:
    `[1, num_signers, 0..., num_ixs, {num_accounts, data_len (u16 LE), data}...]`. -/
def passthroughIx (signers : List Bytes) (ixs : List Instr) : Instr where
  programId := vectorProgram
  accounts := Meta.readonly instructionsSysvar false :: signers.map (Meta.readonly · false) ++
    ixs.flatMap fun ix => Meta.readonly ix.programId false ::
      ix.accounts.map fun m => { m with isSigner := m.isSigner && !signers.contains m.pubkey }
  data := [1, signers.length.toUInt8] ++ signers.map (fun _ => 0) ++ [ixs.length.toUInt8] ++
    ixs.flatMap fun ix => ix.accounts.length.toUInt8 :: le 2 ix.data.length ++ ix.data

/-! ## Message flags (`promote_to_message_flags` in `digest.rs`) -/

/-- Every account every instruction lists, in order. -/
def accountsOf (ixs : List Instr) : List Meta := ixs.flatMap (·.accounts)

/-- Whether the transaction `ixs`, paid by `feePayer`, makes `p` a signer: the fee payer
    always signs, and so does any account an instruction lists as signing. -/
def signerIn (feePayer : Option Bytes) (ixs : List Instr) (p : Bytes) : Bool :=
  feePayer == some p || (accountsOf ixs).any fun m => m.pubkey == p && m.isSigner

/-- Whether the transaction makes `p` writable, likewise. -/
def writableIn (feePayer : Option Bytes) (ixs : List Instr) (p : Bytes) : Bool :=
  feePayer == some p || (accountsOf ixs).any fun m => m.pubkey == p && m.isWritable

/-- `ix` with each account's flags as the transaction `ixs` sets them. -/
def Instr.promote (feePayer : Option Bytes) (ixs : List Instr) (ix : Instr) : Instr :=
  { ix with accounts := ix.accounts.map fun m =>
      { m with isSigner := signerIn feePayer ixs m.pubkey,
               isWritable := writableIn feePayer ixs m.pubkey } }

/-- Every instruction's flags as the SDK computes them (`promote_to_message_flags`,
    `digest.rs:14-36`): what the SDK hashes, and what the runtime writes into the instructions
    sysvar for every account that is neither a reserved account key nor a program called by the
    transaction (see the header). -/
def promote (feePayer : Option Bytes) (ixs : List Instr) : List Instr :=
  ixs.map (Instr.promote feePayer ixs)

/-- **A fee payer that no instruction lists changes no flag.** If neither `fp` nor `fp'` is the
    address of any account the instructions list, `promote` gives every instruction the same
    flags under either fee payer: the fee payer reaches the sysvar only through the flags of an
    account it is (`Readme.md:413`). -/
theorem promote_feePayer_unlisted {fp fp' : Option Bytes} {ixs : List Instr}
    (h : ∀ m ∈ accountsOf ixs, fp ≠ some m.pubkey ∧ fp' ≠ some m.pubkey) :
    promote fp ixs = promote fp' ixs := by
  unfold promote
  apply List.map_congr_left
  intro ix hix
  unfold Instr.promote
  congr 1
  apply List.map_congr_left
  intro m hm
  have hmem : m ∈ accountsOf ixs := List.mem_flatMap.mpr ⟨ix, hix, hm⟩
  obtain ⟨h1, h2⟩ := h m hmem
  have e1 : (fp == some m.pubkey) = false := by simpa using h1
  have e2 : (fp' == some m.pubkey) = false := by simpa using h2
  simp only [signerIn, writableIn, e1, e2, Bool.false_or]

/-! ## The instructions sysvar (`construct_instructions_data`) -/

/-- An account as the sysvar lists it: a flag byte (bit 0 signer, bit 1 writable), then
    the address. -/
def Meta.bytes (m : Meta) : Bytes :=
  ((if m.isSigner then 1 else 0) + (if m.isWritable then 2 else 0)) :: m.pubkey

/-- An instruction's bytes up to its data: `num_accounts` (u16), the accounts, the program
    id, `data_len` (u16). -/
def Instr.head (ix : Instr) : Bytes :=
  le 2 ix.accounts.length ++ ix.accounts.flatMap Meta.bytes ++ ix.programId ++
    le 2 ix.data.length

/-- An instruction in the sysvar: its head, then its data. -/
def Instr.bytes (ix : Instr) : Bytes := ix.head ++ ix.data

/-- Where each instruction starts, the first at `pos`. -/
def starts (pos : Nat) : List Instr → List Nat
  | [] => []
  | ix :: rest => pos :: starts (pos + ix.bytes.length) rest

/-- The instructions sysvar: `num_instructions` (u16), each instruction's start (u16),
    the instructions, and a u16 footer with the index of the instruction running.
    `construct_instructions_data` leaves the footer zero, the runtime sets it, and
    `advance_message` sets it to the `Advance`'s index. -/
def sysvar (ixs : List Instr) (current : Nat) : Bytes :=
  le 2 ixs.length ++ (starts (2 + 2 * ixs.length) ixs).flatMap (le 2) ++
    ixs.flatMap Instr.bytes ++ le 2 current

/-! ## The message (`advance_message` in `digest.rs`) -/

/-- What `advance_message` hashes for the transaction `pre ++ [adv] ++ post` paid by
    `feePayer`: the sysvar buffer with the `Advance`'s last `cut` bytes, its next keys and
    signatures, cut out. Line for line as in `digest.rs`: `offset` is where the advance
    starts, and `dataEnd` where its data ends. (`digest.rs:98-99` reads `offset` back from
    the buffer's u16 table; `preimageRead_eq` shows that hashes the same bytes for any buffer
    of at most 64 KiB.) -/
def preimage (feePayer : Option Bytes) (pre : List Instr) (adv : Instr) (post : List Instr) :
    Bytes :=
  let all := promote feePayer (pre ++ adv :: post)
  let buffer := sysvar all pre.length
  let offset := (starts (2 + 2 * all.length) all).getD pre.length 0
  let dataEnd := offset + 2 + 33 * adv.accounts.length + 32 + 2 + adv.data.length
  let cut := adv.data.length - 1 - validUntilLen
  buffer.take (dataEnd - cut) ++ buffer.drop dataEnd

/-- The message every signer of `adv` approves. `advance_message` builds `adv` with zeros
    for signatures; `preimage_ignores_cut` shows real ones give the same message. -/
def advanceMessage (C : Crypto) (feePayer : Option Bytes) (pre : List Instr) (adv : Instr)
    (post : List Instr) : Bytes :=
  C.hash (preimage feePayer pre adv post)

/-- **Resubmitting the same instructions with another fee payer hashes the same bytes**, when
    neither fee payer is an account of any instruction (`promote_feePayer_unlisted`). This is the
    step the replay in `VectorModel/Lifecycle.lean` relies on: a third party can send the owner's
    instructions unchanged under its own fee payer. -/
theorem preimage_feePayer_unlisted {fp fp' : Option Bytes} {pre post : List Instr} {adv : Instr}
    (h : ∀ m ∈ accountsOf (pre ++ adv :: post), fp ≠ some m.pubkey ∧ fp' ≠ some m.pubkey) :
    preimage fp pre adv post = preimage fp' pre adv post := by
  unfold preimage
  rw [promote_feePayer_unlisted h]

/-- …so it gives every `Advance` the same message. -/
theorem advanceMessage_feePayer_unlisted (C : Crypto) {fp fp' : Option Bytes}
    {pre post : List Instr} {adv : Instr}
    (h : ∀ m ∈ accountsOf (pre ++ adv :: post), fp ≠ some m.pubkey ∧ fp' ≠ some m.pubkey) :
    advanceMessage C fp pre adv post = advanceMessage C fp' pre adv post := by
  unfold advanceMessage
  rw [preimage_feePayer_unlisted h]

/-! ## What the program reads (`Advance::process`, `Passthrough::try_from`) -/

/-- `Advance::process`, reading its accounts and data: each vector account, then the
    nonce account right after it if the next account is one (`NonceAccount::is`), then
    its next key and signature off the front of the data, as long as its scheme says.
    The data must end with the last signature. `accounts` leaves out the final
    instructions sysvar. `none` is an error of the program. -/
def readEntries (st : State) : List Bytes → Bytes → Option (List Entry)
  | [], data => if data.isEmpty then some [] else none
  | v :: rest, data =>
    match st.acct v with
    | .vector a =>
      let k := a.scheme.nextKeyLen
      let n := k + sigLen a.scheme
      if data.length < n then none else
      let entry (na : Option Bytes) : Entry :=
        { vector := v, nonceAcct := na, nextKey := data.take k,
          sig := (data.drop k).take (sigLen a.scheme) }
      match rest with
      | na :: rest' =>
        match st.acct na with
        | .nonce _ => (entry (some na) :: ·) <$> readEntries st rest' (data.drop n)
        | _ => (entry none :: ·) <$> readEntries st (na :: rest') (data.drop n)
      | [] => (entry none :: ·) <$> readEntries st [] (data.drop n)
    | _ => none

/-- How the model sees one instruction of a transaction over the accounts `st`, by its
    program and first byte (`process_instruction` in `lib.rs`): the Vector program's
    `Advance` (0) and `Passthrough` (1), or `other` for its lifecycle instructions (2 to 5)
    and any other program's. An `Advance` lists the instructions sysvar last and a
    `Passthrough` lists it first. A `Passthrough`'s signers are the `num_signers` accounts
    after it. `none` for bytes the program rejects before acting: no discriminator or an
    unknown one, the sysvar out of place, no `valid_until` or `num_signers`, or `Advance`
    data that doesn't split into its signers' next keys and signatures. -/
def toIx (st : State) (ix : Instr) : Option Ix :=
  if ix.programId ≠ vectorProgram then some .other else
  let keys := ix.accounts.map (·.pubkey)
  match ix.data with
  | 0 :: rest =>
    if keys.getLast? ≠ some instructionsSysvar ∨ rest.length < validUntilLen then none else
    (Ix.advance (leNat (rest.take validUntilLen)) ·) <$>
      readEntries st keys.dropLast (rest.drop validUntilLen)
  | [1] => none
  | 1 :: n :: _ =>
    if keys.head? ≠ some instructionsSysvar then none else
    some (.passthrough ((keys.drop 1).take n.toNat))
  | d :: _ => if d.toNat ≤ 5 then some .other else none
  | [] => none

/-! ## Program-derived addresses (`solana-address`) -/

/-- `PDA_MARKER`. -/
def pdaMarker : Bytes := "ProgramDerivedAddress".toUTF8.toList

/-- `create_program_address`, before its curve check: the hash of the seeds, the program
    id and the marker. -/
def pdaHash (H : Bytes → Bytes) (seeds : List Bytes) (program : Bytes) : Bytes :=
  H (seeds.flatten ++ program ++ pdaMarker)

/-- `b ^ e % m`, by squaring. -/
def powMod (b e m : Nat) : Nat :=
  if _h : e = 0 then 1 % m else
  let r := powMod b (e / 2) m
  if e % 2 = 0 then r * r % m else r * r % m * b % m
termination_by e
decreasing_by omega

/-- Curve25519's field: `p = 2²⁵⁵ - 19`. -/
def fieldP : Nat := 2 ^ 255 - 19

/-- Ed25519's `d = -121665 / 121666` in the field. -/
def edwardsD : Nat := (fieldP - 121665) * powMod 121666 (fieldP - 2) fieldP % fieldP

/-- `bytes_are_curve_point`: whether curve25519-dalek decompresses the 32 bytes to a point.
    It reads `y` from the low 255 bits, little-endian, and finds an `x` exactly when
    `u / v = (y² - 1) / (d·y² + 1)` is a square: `u = 0`, or Euler's criterion holds. -/
def onCurve (b : Bytes) : Bool :=
  let p := fieldP
  let y := leNat b % 2 ^ 255 % p
  let yy := y * y % p
  let u := (yy + p - 1) % p
  let v := (edwardsD * yy + 1) % p
  u == 0 || powMod (u * powMod v (p - 2) p % p) ((p - 1) / 2) p == 1

/-- `find_program_address`: the first bump from 255 down to 1 whose address is off the
    curve, with that address. -/
def findPda (H : Bytes → Bytes) (seeds : List Bytes) (program : Bytes) :
    Option (Bytes × Nat) :=
  ((List.range 255).map (255 - ·)).findSome? fun bump =>
    let a := pdaHash H (seeds ++ [[bump.toUInt8]]) program
    if onCurve a then none else some (a, bump)

/-- `VECTOR_SEED`, the first seed of every vector account's address. -/
def vectorSeed : Bytes := "vector".toUTF8.toList

/-- `find_vector_pda`: a vector account's address and bump, from seeds
    `["vector", [scheme], SHA256(identity)]`. -/
def findVectorPda (H : Bytes → Bytes) (s : Scheme) (identity : Bytes) : Option (Bytes × Nat) :=
  findPda H [vectorSeed, [s.id.toUInt8], H identity] vectorProgram

/-- `find_system_pda`: the vector account's system PDA and its bump, from seeds `[vector]`. -/
def findSystemPda (H : Bytes → Bytes) (vector : Bytes) : Option (Bytes × Nat) :=
  findPda H [vector] vectorProgram

/-! ## What the cut keeps

`Advance` data is `[0, valid_until (8 bytes), next keys and signatures]`. The message
leaves out exactly the next keys and signatures: every byte of the sysvar before the
advance's data and after it stays in, and so do the data's first 9 bytes. -/

/-- The sysvar's bytes before the advance's data: the header, every instruction before the
    advance, and the advance's head. -/
def beforeData (feePayer : Option Bytes) (pre : List Instr) (adv : Instr) (post : List Instr) :
    Bytes :=
  let all := promote feePayer (pre ++ adv :: post)
  le 2 all.length ++ (starts (2 + 2 * all.length) all).flatMap (le 2) ++
    (pre.map (Instr.promote feePayer (pre ++ adv :: post))).flatMap Instr.bytes ++
    (Instr.promote feePayer (pre ++ adv :: post) adv).head

/-- The sysvar's bytes after the advance's data: every instruction after it, and the
    footer. -/
def afterData (feePayer : Option Bytes) (pre : List Instr) (adv : Instr) (post : List Instr) :
    Bytes :=
  (post.map (Instr.promote feePayer (pre ++ adv :: post))).flatMap Instr.bytes ++
    le 2 pre.length

@[simp] theorem Instr.promote_programId (feePayer : Option Bytes) (ixs : List Instr)
    (ix : Instr) : (Instr.promote feePayer ixs ix).programId = ix.programId := rfl

@[simp] theorem Instr.promote_data (feePayer : Option Bytes) (ixs : List Instr) (ix : Instr) :
    (Instr.promote feePayer ixs ix).data = ix.data := rfl

@[simp] theorem Instr.length_promote_accounts (feePayer : Option Bytes) (ixs : List Instr)
    (ix : Instr) : (Instr.promote feePayer ixs ix).accounts.length = ix.accounts.length := by
  simp [Instr.promote]

theorem promote_split (feePayer : Option Bytes) (pre : List Instr) (adv : Instr)
    (post : List Instr) :
    promote feePayer (pre ++ adv :: post) =
      pre.map (Instr.promote feePayer (pre ++ adv :: post)) ++
        Instr.promote feePayer (pre ++ adv :: post) adv ::
          post.map (Instr.promote feePayer (pre ++ adv :: post)) := by
  simp only [promote, List.map_append, List.map_cons]

/-- The sysvar is the bytes before the advance's data, its data, and the bytes after. -/
theorem sysvar_split (feePayer : Option Bytes) (pre : List Instr) (adv : Instr)
    (post : List Instr) :
    sysvar (promote feePayer (pre ++ adv :: post)) pre.length =
      beforeData feePayer pre adv post ++ adv.data ++ afterData feePayer pre adv post := by
  have h : (promote feePayer (pre ++ adv :: post)).flatMap Instr.bytes =
      (pre.map (Instr.promote feePayer (pre ++ adv :: post))).flatMap Instr.bytes ++
        ((Instr.promote feePayer (pre ++ adv :: post) adv).head ++ adv.data ++
          (post.map (Instr.promote feePayer (pre ++ adv :: post))).flatMap Instr.bytes) := by
    rw [promote_split, List.flatMap_append, List.flatMap_cons]
    rfl
  simp only [sysvar, beforeData, afterData]
  rw [h]
  simp only [List.append_assoc]

theorem length_starts (pos : Nat) (l : List Instr) : (starts pos l).length = l.length := by
  induction l generalizing pos with
  | nil => rfl
  | cons ix l ih => simp [starts, ih]

theorem starts_append (pos : Nat) (l₁ l₂ : List Instr) :
    starts pos (l₁ ++ l₂) =
      starts pos l₁ ++ starts (pos + (l₁.flatMap Instr.bytes).length) l₂ := by
  induction l₁ generalizing pos with
  | nil => simp [starts]
  | cons ix l ih => simp [starts, ih, Nat.add_assoc]

/-- An instruction starts after the header (`pos`) and every instruction before it. -/
theorem starts_getD (pos : Nat) (l₁ : List Instr) (ix : Instr) (l₂ : List Instr) :
    (starts pos (l₁ ++ ix :: l₂)).getD l₁.length 0 = pos + (l₁.flatMap Instr.bytes).length := by
  rw [starts_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [length_starts]; exact Nat.le_refl _), length_starts,
    Nat.sub_self]
  rfl

theorem length_flatMap_le (k : Nat) (l : List Nat) : (l.flatMap (le k)).length = k * l.length := by
  induction l with
  | nil => rfl
  | cons n l ih => simp only [List.flatMap_cons, List.length_append, length_le, ih,
      List.length_cons, Nat.mul_succ]; omega

theorem length_flatMap_meta (ms : List Meta) (hk : ∀ m ∈ ms, m.pubkey.length = 32) :
    (ms.flatMap Meta.bytes).length = 33 * ms.length := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Meta.bytes]
    rw [hk m List.mem_cons_self, ih fun m' h => hk m' (List.mem_cons_of_mem _ h)]
    omega

/-- An instruction's head is `2 + 33 * accounts + 32 + 2` bytes, as `digest.rs` counts,
    when every address in it is 32 bytes. -/
theorem length_head (ix : Instr) (hk : ∀ m ∈ ix.accounts, m.pubkey.length = 32)
    (hp : ix.programId.length = 32) :
    ix.head.length = 2 + 33 * ix.accounts.length + 32 + 2 := by
  simp only [Instr.head, List.length_append, length_le, hp, length_flatMap_meta _ hk]

/-- **The cut keeps the advance's discriminator and `valid_until`, and drops only what
    follows them.** The bytes `advance_message` hashes are the sysvar's bytes before the
    advance's data, the data's first `1 + 8` bytes, and the sysvar's bytes after the data.
    The advance's program id and account addresses are 32 bytes, as Solana's are. -/
theorem preimage_eq (feePayer : Option Bytes) (pre : List Instr) (adv : Instr)
    (post : List Instr) (hk : ∀ m ∈ adv.accounts, m.pubkey.length = 32)
    (hp : adv.programId.length = 32) (h9 : 1 + validUntilLen ≤ adv.data.length) :
    preimage feePayer pre adv post =
      beforeData feePayer pre adv post ++ adv.data.take (1 + validUntilLen) ++
        afterData feePayer pre adv post := by
  have hk' : ∀ m ∈ (Instr.promote feePayer (pre ++ adv :: post) adv).accounts,
      m.pubkey.length = 32 := by
    intro m hm
    simp only [Instr.promote, List.mem_map] at hm
    obtain ⟨m', hm', rfl⟩ := hm
    exact hk m' hm'
  -- Where the advance's data starts, as `digest.rs` computes it.
  have hlen : (beforeData feePayer pre adv post).length =
      (starts (2 + 2 * (promote feePayer (pre ++ adv :: post)).length)
        (promote feePayer (pre ++ adv :: post))).getD pre.length 0 +
        2 + 33 * adv.accounts.length + 32 + 2 := by
    have hs := starts_getD (2 + 2 * (promote feePayer (pre ++ adv :: post)).length)
      (pre.map (Instr.promote feePayer (pre ++ adv :: post)))
      (Instr.promote feePayer (pre ++ adv :: post) adv)
      (post.map (Instr.promote feePayer (pre ++ adv :: post)))
    rw [List.length_map, ← promote_split] at hs
    rw [hs]
    simp only [beforeData, List.length_append, length_le, length_flatMap_le, length_starts,
      length_head _ hk' hp, Instr.length_promote_accounts]
    omega
  simp only [preimage]
  rw [sysvar_split, ← hlen]
  have hcut : (beforeData feePayer pre adv post).length + adv.data.length -
      (adv.data.length - 1 - validUntilLen) =
      (beforeData feePayer pre adv post).length + (1 + validUntilLen) := by
    omega
  rw [hcut, List.append_assoc, List.take_length_add_append, List.take_append_of_le_length h9,
    List.drop_length_add_append, List.drop_left]

@[simp] theorem Instr.promote_with_data (feePayer : Option Bytes) (ixs : List Instr)
    (ix : Instr) (d : Bytes) :
    Instr.promote feePayer ixs { ix with data := d } =
      { Instr.promote feePayer ixs ix with data := d } := rfl

theorem Instr.head_with_data (ix : Instr) {d : Bytes} (h : d.length = ix.data.length) :
    ({ ix with data := d } : Instr).head = ix.head := by
  simp [Instr.head, h]

theorem Instr.length_bytes_with_data (ix : Instr) {d : Bytes} (h : d.length = ix.data.length) :
    ({ ix with data := d } : Instr).bytes.length = ix.bytes.length := by
  simp only [Instr.bytes, List.length_append, Instr.head_with_data ix h, h]

theorem starts_with_data (pos : Nat) (l₁ : List Instr) (ix : Instr) (l₂ : List Instr)
    {d : Bytes} (h : d.length = ix.data.length) :
    starts pos (l₁ ++ { ix with data := d } :: l₂) = starts pos (l₁ ++ ix :: l₂) := by
  rw [starts_append, starts_append]
  simp only [starts, Instr.length_bytes_with_data ix h]

theorem Instr.promote_congr (feePayer : Option Bytes) {ixs ixs' : List Instr}
    (h : accountsOf ixs = accountsOf ixs') :
    Instr.promote feePayer ixs = Instr.promote feePayer ixs' := by
  funext ix
  simp only [Instr.promote, signerIn, writableIn, h]

/-- **Only the length of what the cut drops matters.** An advance whose data has the same
    length and the same first `1 + 8` bytes has the same message, whatever its next keys and
    signatures. So the message from the zero placeholders `advance_message` uses is the
    message of the signed transaction, and no signature is over its own bytes. -/
theorem preimage_ignores_cut (feePayer : Option Bytes) (pre : List Instr) (adv : Instr)
    (post : List Instr) {d : Bytes} (hk : ∀ m ∈ adv.accounts, m.pubkey.length = 32)
    (hp : adv.programId.length = 32) (h9 : 1 + validUntilLen ≤ adv.data.length)
    (hlen : d.length = adv.data.length)
    (hd : d.take (1 + validUntilLen) = adv.data.take (1 + validUntilLen)) :
    preimage feePayer pre { adv with data := d } post = preimage feePayer pre adv post := by
  have hP : Instr.promote feePayer (pre ++ { adv with data := d } :: post) =
      Instr.promote feePayer (pre ++ adv :: post) :=
    Instr.promote_congr feePayer (by simp [accountsOf, List.flatMap_append])
  have hA : promote feePayer (pre ++ { adv with data := d } :: post) =
      pre.map (Instr.promote feePayer (pre ++ adv :: post)) ++
        { Instr.promote feePayer (pre ++ adv :: post) adv with data := d } ::
          post.map (Instr.promote feePayer (pre ++ adv :: post)) := by
    rw [promote_split, hP, Instr.promote_with_data]
  have hlen' : d.length = (Instr.promote feePayer (pre ++ adv :: post) adv).data.length := hlen
  rw [preimage_eq feePayer pre { adv with data := d } post hk hp (by rw [hlen]; exact h9),
    preimage_eq feePayer pre adv post hk hp h9, hd]
  simp only [beforeData, afterData, hA, hP, promote_split feePayer pre adv post,
    Instr.promote_with_data, starts_with_data _ _ _ _ hlen', Instr.head_with_data _ hlen',
    List.length_append, List.length_cons, List.length_map]

theorem infix_flatMap_of_mem {α β : Type} {f : α → List β} {x : α} :
    ∀ {l : List α}, x ∈ l → f x <:+: l.flatMap f
  | y :: l, h => by
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact (List.prefix_append _ _).isInfix
    · exact (infix_flatMap_of_mem h).trans (List.suffix_append _ _).isInfix

/-- **The message covers every other instruction, byte for byte.** Each instruction before or
    after the advance is among the bytes hashed, whole, with the flags the transaction gives
    it. This says only that those bytes are in. That they also determine the instructions, so
    a signer approves exactly the `Passthrough` beside it and nothing else in its place, is
    `preimage_eq_iff` for the bytes of well-formed transactions,
    `advanceMessage_fixes_others` for the message, when SHA-256 has no collision between the
    two preimages, and `Binding.passthrough_binds_transaction` for a signature the program
    verified, when that verification is no forgery. -/
theorem preimage_covers (feePayer : Option Bytes) (pre : List Instr) (adv : Instr)
    (post : List Instr) (hk : ∀ m ∈ adv.accounts, m.pubkey.length = 32)
    (hp : adv.programId.length = 32) (h9 : 1 + validUntilLen ≤ adv.data.length)
    {ix : Instr} (hix : ix ∈ pre ++ post) :
    (Instr.promote feePayer (pre ++ adv :: post) ix).bytes <:+:
      preimage feePayer pre adv post := by
  rw [preimage_eq feePayer pre adv post hk hp h9]
  rcases List.mem_append.mp hix with h | h
  · refine (infix_flatMap_of_mem (f := Instr.bytes) (List.mem_map_of_mem h)).trans
      ⟨le 2 (promote feePayer (pre ++ adv :: post)).length ++
        (starts (2 + 2 * (promote feePayer (pre ++ adv :: post)).length)
          (promote feePayer (pre ++ adv :: post))).flatMap (le 2),
        (Instr.promote feePayer (pre ++ adv :: post) adv).head ++
          adv.data.take (1 + validUntilLen) ++ afterData feePayer pre adv post, ?_⟩
    simp only [beforeData, List.append_assoc]
  · refine (infix_flatMap_of_mem (f := Instr.bytes) (List.mem_map_of_mem h)).trans
      ⟨beforeData feePayer pre adv post ++ adv.data.take (1 + validUntilLen),
        le 2 pre.length, ?_⟩
    simp only [afterData, List.append_assoc]

/-! ## Reading the offset back

`digest.rs:98-99` reads the advance's offset back from the buffer's u16 table, where
`preimage` takes the number itself. The two agree whenever every offset fits its u16, which
holds once the whole buffer is at most 64 KiB. -/

theorem le_two (n : Nat) : le 2 n = [n.toUInt8, (n / 256).toUInt8] := by
  simp [le, List.range_succ]

/-- A u16 read back is the number written, modulo 2¹⁶. -/
theorem leNat_le_two (n : Nat) : leNat (le 2 n) = n % 2 ^ 16 := by
  rw [le_two]
  simp [leNat]
  omega

theorem drop_flatMap_le_two (l : List Nat) (r : Bytes) (k : Nat) (hk : k ≤ l.length) :
    (l.flatMap (le 2) ++ r).drop (2 * k) = (l.drop k).flatMap (le 2) ++ r := by
  induction l generalizing k with
  | nil => simp at hk; subst hk; simp
  | cons x l ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.flatMap_cons, List.append_assoc]
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, ← List.drop_drop,
        List.drop_left' (length_le 2 x)]
      exact ih k (by simp at hk; omega)

/-- No instruction starts past the end of the instructions. -/
theorem getElem_starts_le (pos : Nat) (l : List Instr) (i : Nat)
    (hi : i < (starts pos l).length) :
    (starts pos l)[i] ≤ pos + (l.flatMap Instr.bytes).length := by
  induction l generalizing pos i with
  | nil => simp [starts] at hi
  | cons ix l ih =>
    cases i with
    | zero => simp [starts]
    | succ i =>
      simp only [starts, List.getElem_cons_succ, List.flatMap_cons, List.length_append]
      have := ih (pos + ix.bytes.length) i (by simpa [starts] using hi)
      omega

/-- `preimage` as `digest.rs:98-106` computes it, line for line: `offset` is read back, a
    little-endian u16, from the table entry at `2 + 2 * advance_index`. -/
def preimageRead (feePayer : Option Bytes) (pre : List Instr) (adv : Instr)
    (post : List Instr) : Bytes :=
  let all := promote feePayer (pre ++ adv :: post)
  let buffer := sysvar all pre.length
  let offset := leNat ((buffer.drop (2 + 2 * pre.length)).take 2)
  let dataEnd := offset + 2 + 33 * adv.accounts.length + 32 + 2 + adv.data.length
  let cut := adv.data.length - 1 - validUntilLen
  buffer.take (dataEnd - cut) ++ buffer.drop dataEnd

/-- In a sysvar of at most 64 KiB, the u16 table holds the advance's offset exactly. -/
theorem offset_read (feePayer : Option Bytes) (pre : List Instr) (adv : Instr)
    (post : List Instr)
    (hsize : (sysvar (promote feePayer (pre ++ adv :: post)) pre.length).length ≤ 2 ^ 16) :
    leNat (((sysvar (promote feePayer (pre ++ adv :: post)) pre.length).drop
        (2 + 2 * pre.length)).take 2) =
      (starts (2 + 2 * (promote feePayer (pre ++ adv :: post)).length)
        (promote feePayer (pre ++ adv :: post))).getD pre.length 0 := by
  generalize hall : promote feePayer (pre ++ adv :: post) = all at hsize ⊢
  have hlen : pre.length < all.length := by
    rw [← hall]; simp [promote]
  have hS : pre.length < (starts (2 + 2 * all.length) all).length := by
    rw [length_starts]; exact hlen
  simp only [sysvar, List.append_assoc]
  rw [← List.drop_drop, List.drop_left' (length_le 2 _),
    drop_flatMap_le_two _ _ _ (Nat.le_of_lt hS), List.drop_eq_getElem_cons hS]
  simp only [List.flatMap_cons, List.append_assoc]
  rw [List.take_left' (length_le 2 _), leNat_le_two, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hS, Option.getD_some]
  apply Nat.mod_eq_of_lt
  have h₁ := getElem_starts_le (2 + 2 * all.length) all pre.length hS
  simp only [sysvar, List.length_append, length_le, length_flatMap_le, length_starts] at hsize
  omega

/-- **Reading the offset back changes nothing.** For a sysvar of at most 64 KiB, the bytes
    `digest.rs` hashes, with the offset it reads from the table, are `preimage`'s. (The bound is
    stronger than needed: only the `Advance`'s own offset must fit its u16, and
    solana-instructions-sysvar 4.0.0 refuses a sysvar where any offset does not,
    `src/lib.rs:134-135`.) -/
theorem preimageRead_eq (feePayer : Option Bytes) (pre : List Instr) (adv : Instr)
    (post : List Instr)
    (hsize : (sysvar (promote feePayer (pre ++ adv :: post)) pre.length).length ≤ 2 ^ 16) :
    preimageRead feePayer pre adv post = preimage feePayer pre adv post := by
  simp only [preimageRead, preimage]
  rw [offset_read feePayer pre adv post hsize]

/-! ## The bytes determine the transaction

`preimage_covers` says every other instruction is among the bytes `advance_message` hashes.
The converse holds as well. `serialize_instructions` (read in solana-instructions-sysvar
3.0.1, `src/lib.rs:115-145`; Vector's `crates/core/Cargo.toml:15` asks for 3.0.0) writes each
count and length as a u16 (`as u16`) ahead of what it counts, and every address is 32 bytes.
So once each of those u16s holds its number exactly, the bytes parse back field by field, and
two transactions with the same bytes have the same instructions. Only the executing
`Advance`'s next keys and signatures are not in the bytes, and only their length shows. -/

/-- An instruction the sysvar writes exactly: its program id and every account address are
    32 bytes, as Solana's addresses are, and its account count and data length fit the u16s
    they are written in (`num_accounts`, `data_len`). -/
structure Instr.WellFormed (ix : Instr) : Prop where
  programId : ix.programId.length = 32
  pubkeys : ∀ m ∈ ix.accounts, m.pubkey.length = 32
  accounts : ix.accounts.length < 2 ^ 16
  data : ix.data.length < 2 ^ 16

instance (ix : Instr) : Decidable ix.WellFormed :=
  decidable_of_iff (ix.programId.length = 32 ∧ (∀ m ∈ ix.accounts, m.pubkey.length = 32) ∧
      ix.accounts.length < 2 ^ 16 ∧ ix.data.length < 2 ^ 16)
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

/-- A transaction the sysvar writes exactly, but for its offsets table: fewer than 2¹⁶
    instructions, so `num_instructions` and the footer's index are exact, and every
    instruction well formed. The theorems below never read the offsets back, and the table is
    two bytes per instruction on both sides, so they need no bound on it; `preimageRead_eq`
    is where the buffer's total size matters. -/
structure WellFormed (ixs : List Instr) : Prop where
  count : ixs.length < 2 ^ 16
  each : ∀ ix ∈ ixs, ix.WellFormed

instance (ixs : List Instr) : Decidable (WellFormed ixs) :=
  decidable_of_iff (ixs.length < 2 ^ 16 ∧ ∀ ix ∈ ixs, ix.WellFormed)
    ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

/-- Promotion changes flags only, so it keeps an instruction well formed. -/
theorem Instr.WellFormed.promote {ix : Instr} (h : ix.WellFormed) (feePayer : Option Bytes)
    (ixs : List Instr) : (Instr.promote feePayer ixs ix).WellFormed where
  programId := h.programId
  pubkeys := by
    intro m hm
    simp only [Instr.promote, List.mem_map] at hm
    obtain ⟨m', hm', rfl⟩ := hm
    exact h.pubkeys m' hm'
  accounts := by rw [Instr.length_promote_accounts]; exact h.accounts
  data := h.data

/-- Every instruction of a well-formed transaction, with the flags the transaction gives it,
    is well formed. -/
theorem WellFormed.promote {pre post : List Instr} {adv : Instr}
    (hw : WellFormed (pre ++ adv :: post)) (feePayer : Option Bytes) :
    (∀ ix ∈ pre.map (Instr.promote feePayer (pre ++ adv :: post)), ix.WellFormed) ∧
      (Instr.promote feePayer (pre ++ adv :: post) adv).WellFormed ∧
      ∀ ix ∈ post.map (Instr.promote feePayer (pre ++ adv :: post)), ix.WellFormed := by
  refine ⟨?_, (hw.each adv (by simp)).promote _ _, ?_⟩ <;>
  · intro ix hix
    obtain ⟨ix₀, h₀, rfl⟩ := List.mem_map.mp hix
    exact (hw.each ix₀ (by simp [h₀])).promote _ _

/-- Two numbers below 2¹⁶ with the same u16 bytes are equal. -/
theorem le_two_inj {n m : Nat} (hn : n < 2 ^ 16) (hm : m < 2 ^ 16) (h : le 2 n = le 2 m) :
    n = m := by
  rw [le_two, le_two] at h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨h₁, h₂⟩ := h
  have e₁ := congrArg UInt8.toNat h₁
  have e₂ := congrArg UInt8.toNat h₂
  simp at e₁ e₂
  omega

/-- An account's flag byte names both of its flags. -/
theorem Meta.flag_inj {s w s' w' : Bool}
    (h : ((if s then 1 else 0) + (if w then 2 else 0) : UInt8) =
      (if s' then 1 else 0) + (if w' then 2 else 0)) : s = s' ∧ w = w' := by
  revert h; cases s <;> cases w <;> cases s' <;> cases w' <;> decide

/-- Two lists of as many accounts, every address 32 bytes, whose bytes begin two equal
    buffers, are the same, and so are the bytes after them. -/
theorem flatMap_meta_inj {ms ms' : List Meta} {r r' : Bytes}
    (hk : ∀ m ∈ ms, m.pubkey.length = 32) (hk' : ∀ m ∈ ms', m.pubkey.length = 32)
    (hl : ms.length = ms'.length)
    (h : ms.flatMap Meta.bytes ++ r = ms'.flatMap Meta.bytes ++ r') : ms = ms' ∧ r = r' := by
  induction ms generalizing ms' with
  | nil =>
    cases ms' with
    | nil => simpa using h
    | cons => simp at hl
  | cons m ms ih =>
    cases ms' with
    | nil => simp at hl
    | cons m' ms' =>
      simp only [List.flatMap_cons, Meta.bytes, List.cons_append, List.cons.injEq,
        List.append_assoc] at h
      obtain ⟨hf, h⟩ := h
      obtain ⟨hpk, h⟩ := List.append_inj h
        (by rw [hk m List.mem_cons_self, hk' m' List.mem_cons_self])
      obtain ⟨hs, hw⟩ := Meta.flag_inj hf
      obtain ⟨hms, hr⟩ := ih (fun x hx => hk x (List.mem_cons_of_mem _ hx))
        (fun x hx => hk' x (List.mem_cons_of_mem _ hx)) (by simpa using hl) h
      refine ⟨?_, hr⟩
      cases m; cases m'
      simp_all

/-- Two well-formed instructions whose heads begin two equal buffers have the same accounts,
    the same program id and the same data length, and the bytes after the heads are equal. -/
theorem Instr.head_inj {ix ix' : Instr} {r r' : Bytes} (hw : ix.WellFormed)
    (hw' : ix'.WellFormed) (h : ix.head ++ r = ix'.head ++ r') :
    ix.accounts = ix'.accounts ∧ ix.programId = ix'.programId ∧
      ix.data.length = ix'.data.length ∧ r = r' := by
  simp only [Instr.head, List.append_assoc] at h
  obtain ⟨h₁, h⟩ := List.append_inj h (by simp)
  obtain ⟨hacc, h⟩ := flatMap_meta_inj hw.pubkeys hw'.pubkeys
    (le_two_inj hw.accounts hw'.accounts h₁) h
  obtain ⟨hp, h⟩ := List.append_inj h (by rw [hw.programId, hw'.programId])
  obtain ⟨h₂, hr⟩ := List.append_inj h (by simp)
  exact ⟨hacc, hp, le_two_inj hw.data hw'.data h₂, hr⟩

/-- Two well-formed instructions whose bytes begin two equal buffers are the same, and so
    are the bytes after them. -/
theorem Instr.bytes_inj {ix ix' : Instr} {r r' : Bytes} (hw : ix.WellFormed)
    (hw' : ix'.WellFormed) (h : ix.bytes ++ r = ix'.bytes ++ r') : ix = ix' ∧ r = r' := by
  simp only [Instr.bytes, List.append_assoc] at h
  obtain ⟨hacc, hp, hd, h⟩ := Instr.head_inj hw hw' h
  obtain ⟨hdata, hr⟩ := List.append_inj h hd
  refine ⟨?_, hr⟩
  cases ix; cases ix'
  simp_all

/-- Two lists of as many well-formed instructions whose bytes begin two equal buffers are
    the same, and so are the bytes after them. -/
theorem flatMap_bytes_inj {l l' : List Instr} {r r' : Bytes}
    (hw : ∀ ix ∈ l, ix.WellFormed) (hw' : ∀ ix ∈ l', ix.WellFormed)
    (hl : l.length = l'.length)
    (h : l.flatMap Instr.bytes ++ r = l'.flatMap Instr.bytes ++ r') : l = l' ∧ r = r' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => simpa using h
    | cons => simp at hl
  | cons ix l ih =>
    cases l' with
    | nil => simp at hl
    | cons ix' l' =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨hix, h⟩ := Instr.bytes_inj (hw ix List.mem_cons_self)
        (hw' ix' List.mem_cons_self) h
      obtain ⟨hl', hr⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
        (fun x hx => hw' x (List.mem_cons_of_mem _ hx)) (by simpa using hl) h
      exact ⟨by rw [hix, hl'], hr⟩

/-- The transaction `pre ++ adv :: post` paid by `fp`, running `adv`, and the transaction
    `pre' ++ adv' :: post'` paid by `fp'`, running `adv'`, agree on everything but the running
    `Advance`'s next keys and signatures:
    * `index`: the `Advance` is at the same index;
    * `dataLength`, `kept`: its data has the same length and the same first `1 + 8` bytes,
      the discriminator and `valid_until`;
    * `programId`, `accounts`: it calls the same program, with the same accounts carrying the
      same flags, as each transaction gives them (`Instr.promote`);
    * `before`, `after`: every instruction before it and every instruction after it is the
      same, with the flags its transaction gives it: same program id, same accounts with the
      same flags, same data.
    The flags the instructions themselves list may differ, and so may the fee payers: the
    sysvar holds neither, only the flags they lead to. -/
structure EqExceptCut (fp : Option Bytes) (pre : List Instr) (adv : Instr) (post : List Instr)
    (fp' : Option Bytes) (pre' : List Instr) (adv' : Instr) (post' : List Instr) : Prop where
  index : pre.length = pre'.length
  dataLength : adv.data.length = adv'.data.length
  kept : adv.data.take (1 + validUntilLen) = adv'.data.take (1 + validUntilLen)
  programId : adv.programId = adv'.programId
  accounts : (Instr.promote fp (pre ++ adv :: post) adv).accounts =
    (Instr.promote fp' (pre' ++ adv' :: post') adv').accounts
  before : pre.map (Instr.promote fp (pre ++ adv :: post)) =
    pre'.map (Instr.promote fp' (pre' ++ adv' :: post'))
  after : post.map (Instr.promote fp (pre ++ adv :: post)) =
    post'.map (Instr.promote fp' (pre' ++ adv' :: post'))

/-- **The bytes `advance_message` hashes determine the transaction.** Two well-formed
    transactions with the same preimage, each running an `Advance` whose data holds at least
    the discriminator and `valid_until` (`lib.rs:35-37` and `advance.rs:97-100` reject less),
    agree on all of `EqExceptCut`. This is about bytes alone: it assumes nothing about
    SHA-256. -/
theorem preimage_inj {fp fp' : Option Bytes} {pre post pre' post' : List Instr}
    {adv adv' : Instr}
    (hw : WellFormed (pre ++ adv :: post)) (hw' : WellFormed (pre' ++ adv' :: post'))
    (h9 : 1 + validUntilLen ≤ adv.data.length) (h9' : 1 + validUntilLen ≤ adv'.data.length)
    (h : preimage fp pre adv post = preimage fp' pre' adv' post') :
    EqExceptCut fp pre adv post fp' pre' adv' post' := by
  have ha : adv.WellFormed := hw.each adv (by simp)
  have ha' : adv'.WellFormed := hw'.each adv' (by simp)
  obtain ⟨hpre, hadv, hpost⟩ := hw.promote fp
  obtain ⟨hpre', hadv', hpost'⟩ := hw'.promote fp'
  have hN := hw.count
  have hN' := hw'.count
  simp only [List.length_append, List.length_cons] at hN hN'
  rw [preimage_eq fp pre adv post ha.pubkeys ha.programId h9,
    preimage_eq fp' pre' adv' post' ha'.pubkeys ha'.programId h9'] at h
  simp only [beforeData, afterData] at h
  -- The footer: the advance's index.
  rw [← List.append_assoc, ← List.append_assoc] at h
  obtain ⟨h, hk⟩ := List.append_inj' h (by simp)
  have hk := le_two_inj (by omega) (by omega) hk
  -- The header: how many instructions.
  simp only [List.append_assoc] at h
  obtain ⟨hn, h⟩ := List.append_inj h (by simp)
  have hn := le_two_inj (by simp [promote]; omega) (by simp [promote]; omega) hn
  -- The offsets table, two bytes per instruction, the same length on both sides.
  obtain ⟨-, h⟩ := List.append_inj h
    (by rw [length_flatMap_le, length_flatMap_le, length_starts, length_starts, hn])
  -- The instructions before the advance.
  obtain ⟨hb, h⟩ := flatMap_bytes_inj hpre hpre' (by simp [hk]) h
  -- The advance's head.
  obtain ⟨hacc, hpid, hlen, h⟩ := Instr.head_inj hadv hadv' h
  -- Its discriminator and `valid_until`.
  obtain ⟨h9eq, h⟩ := List.append_inj h (by simp [validUntilLen] at h9 h9' ⊢; omega)
  -- The instructions after it.
  have hpostlen : post.length = post'.length := by
    simp [promote] at hn; omega
  obtain ⟨ha, -⟩ := flatMap_bytes_inj (r := []) (r' := []) hpost hpost'
    (by simp [hpostlen]) (by simpa using h)
  exact ⟨hk, hlen, h9eq, hpid, hacc, hb, ha⟩

/-- The transaction with the advance's data replaced by `d`, promoted: the flags don't move. -/
theorem promote_with_advance_data (fp : Option Bytes) (pre post : List Instr) (adv : Instr)
    (d : Bytes) :
    promote fp (pre ++ { adv with data := d } :: post) =
      pre.map (Instr.promote fp (pre ++ adv :: post)) ++
        ⟨adv.programId, (Instr.promote fp (pre ++ adv :: post) adv).accounts, d⟩ ::
          post.map (Instr.promote fp (pre ++ adv :: post)) := by
  have hP : Instr.promote fp (pre ++ { adv with data := d } :: post) =
      Instr.promote fp (pre ++ adv :: post) :=
    Instr.promote_congr fp (by simp [accountsOf, List.flatMap_append])
  rw [promote_split, hP]
  rfl

/-- **And nothing else shows.** Two transactions that agree on all of `EqExceptCut` have the
    same preimage. (Addresses must be 32 bytes and the data at least 9, for `preimage_eq`.) -/
theorem preimage_eq_of_eqExceptCut {fp fp' : Option Bytes} {pre post pre' post' : List Instr}
    {adv adv' : Instr}
    (hk : ∀ m ∈ adv.accounts, m.pubkey.length = 32) (hp : adv.programId.length = 32)
    (h9 : 1 + validUntilLen ≤ adv.data.length)
    (hk' : ∀ m ∈ adv'.accounts, m.pubkey.length = 32) (hp' : adv'.programId.length = 32)
    (h9' : 1 + validUntilLen ≤ adv'.data.length)
    (h : EqExceptCut fp pre adv post fp' pre' adv' post') :
    preimage fp pre adv post = preimage fp' pre' adv' post' := by
  -- The first transaction is the second with the advance's data swapped for `adv.data`.
  have hadv : Instr.promote fp (pre ++ adv :: post) adv =
      { Instr.promote fp' (pre' ++ adv' :: post') adv' with data := adv.data } := by
    show (⟨adv.programId, (Instr.promote fp (pre ++ adv :: post) adv).accounts, adv.data⟩ :
      Instr) = ⟨adv'.programId, (Instr.promote fp' (pre' ++ adv' :: post') adv').accounts,
        adv.data⟩
    rw [h.programId, h.accounts]
  have hall : promote fp (pre ++ adv :: post) =
      pre'.map (Instr.promote fp' (pre' ++ adv' :: post')) ++
        { Instr.promote fp' (pre' ++ adv' :: post') adv' with data := adv.data } ::
          post'.map (Instr.promote fp' (pre' ++ adv' :: post')) := by
    rw [promote_split, h.before, h.after, hadv]
  have hd : adv.data.length = (Instr.promote fp' (pre' ++ adv' :: post') adv').data.length :=
    h.dataLength
  have hpost : post.length = post'.length := by
    simpa using congrArg List.length h.after
  have hlen : (promote fp (pre ++ adv :: post)).length =
      (promote fp' (pre' ++ adv' :: post')).length := by
    simp only [promote, List.length_map, List.length_append, List.length_cons, h.index, hpost]
  have hstarts : starts (2 + 2 * (promote fp (pre ++ adv :: post)).length)
      (promote fp (pre ++ adv :: post)) =
      starts (2 + 2 * (promote fp' (pre' ++ adv' :: post')).length)
        (promote fp' (pre' ++ adv' :: post')) := by
    rw [hlen, hall, starts_with_data _ _ _ _ hd, ← promote_split]
  rw [preimage_eq fp pre adv post hk hp h9, preimage_eq fp' pre' adv' post' hk' hp' h9']
  simp only [beforeData, afterData]
  rw [hstarts, hlen, h.before, h.after, h.kept, h.index, hadv, Instr.head_with_data _ hd]

/-- **Equal preimages, exactly when `EqExceptCut`.** For two well-formed transactions, each
    running an `Advance` with at least its discriminator and `valid_until`, the bytes
    `advance_message` hashes are the same exactly when the transactions agree on everything the
    instructions sysvar holds but that `Advance`'s next keys and signatures. Their fee payers,
    and the flags their instructions list, may differ where the flags they lead to agree
    (`EqExceptCut`, and the examples below). -/
theorem preimage_eq_iff {fp fp' : Option Bytes} {pre post pre' post' : List Instr}
    {adv adv' : Instr}
    (hw : WellFormed (pre ++ adv :: post)) (hw' : WellFormed (pre' ++ adv' :: post'))
    (h9 : 1 + validUntilLen ≤ adv.data.length) (h9' : 1 + validUntilLen ≤ adv'.data.length) :
    preimage fp pre adv post = preimage fp' pre' adv' post' ↔
      EqExceptCut fp pre adv post fp' pre' adv' post' := by
  have ha : adv.WellFormed := hw.each adv (by simp)
  have ha' : adv'.WellFormed := hw'.each adv' (by simp)
  exact ⟨preimage_inj hw hw' h9 h9',
    preimage_eq_of_eqExceptCut ha.pubkeys ha.programId h9 ha'.pubkeys ha'.programId h9'⟩

/-- **The same for the bytes `digest.rs` hashes.** With the offset read back from the u16
    table (`preimageRead`), as `digest.rs:98-99` does, the hashed bytes of two well-formed
    transactions whose sysvars are at most 64 KiB, so that every u16 they hold is exact, are
    the same exactly when the transactions agree on all of `EqExceptCut`. -/
theorem preimageRead_eq_iff {fp fp' : Option Bytes} {pre post pre' post' : List Instr}
    {adv adv' : Instr}
    (hw : WellFormed (pre ++ adv :: post)) (hw' : WellFormed (pre' ++ adv' :: post'))
    (hsize : (sysvar (promote fp (pre ++ adv :: post)) pre.length).length ≤ 2 ^ 16)
    (hsize' : (sysvar (promote fp' (pre' ++ adv' :: post')) pre'.length).length ≤ 2 ^ 16)
    (h9 : 1 + validUntilLen ≤ adv.data.length) (h9' : 1 + validUntilLen ≤ adv'.data.length) :
    preimageRead fp pre adv post = preimageRead fp' pre' adv' post' ↔
      EqExceptCut fp pre adv post fp' pre' adv' post' := by
  rw [preimageRead_eq fp pre adv post hsize, preimageRead_eq fp' pre' adv' post' hsize']
  exact preimage_eq_iff hw hw' h9 h9'

/-- `EqExceptCut` as one equation: the two transactions, with their flags and the `Advance`'s
    data cut to its first `1 + 8` bytes, are the same list of instructions. -/
theorem EqExceptCut.promote_eq {fp fp' : Option Bytes} {pre post pre' post' : List Instr}
    {adv adv' : Instr} (h : EqExceptCut fp pre adv post fp' pre' adv' post') :
    promote fp (pre ++ { adv with data := adv.data.take (1 + validUntilLen) } :: post) =
      promote fp' (pre' ++ { adv' with data := adv'.data.take (1 + validUntilLen) } :: post') := by
  rw [promote_with_advance_data, promote_with_advance_data, h.before, h.after, h.programId,
    h.accounts, h.kept]

/-- Two lists that agree before and after one position agree at every other index. -/
theorem getElem?_append_cons_of_ne {α : Type} {pre post pre' post' : List α} {a a' : α}
    (hpre : pre = pre') (hpost : post = post') {i : Nat} (hi : i ≠ pre.length) :
    (pre ++ a :: post)[i]? = (pre' ++ a' :: post')[i]? := by
  subst hpre hpost
  rcases Nat.lt_or_gt_of_ne hi with hi | hi
  · rw [List.getElem?_append_left hi, List.getElem?_append_left hi]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, i - pre.length = j + 1 := ⟨i - pre.length - 1, by omega⟩
    rw [hj, List.getElem?_cons_succ, List.getElem?_cons_succ]

/-- Under `EqExceptCut`, at every index but the running `Advance`'s, the two transactions
    hold the same instruction with the same flags, or both hold none: so they also have the
    same length. -/
theorem EqExceptCut.getElem?_eq {fp fp' : Option Bytes} {pre post pre' post' : List Instr}
    {adv adv' : Instr} (h : EqExceptCut fp pre adv post fp' pre' adv' post') {i : Nat}
    (hi : i ≠ pre.length) :
    (promote fp (pre ++ adv :: post))[i]? = (promote fp' (pre' ++ adv' :: post'))[i]? := by
  rw [promote_split, promote_split]
  exact getElem?_append_cons_of_ne h.before h.after (by simpa using hi)

/-- The program reads an instruction the same way whatever flags it carries: `toIx` looks at
    its program id, its account addresses and its data. -/
theorem toIx_promote (st : State) (feePayer : Option Bytes) (ixs : List Instr) (ix : Instr) :
    toIx st (Instr.promote feePayer ixs ix) = toIx st ix := by
  have hk : (Instr.promote feePayer ixs ix).accounts.map (·.pubkey) =
      ix.accounts.map (·.pubkey) := by
    simp [Instr.promote, List.map_map, Function.comp_def]
  simp only [toIx, Instr.promote_programId, Instr.promote_data, hk]

/-- Under `EqExceptCut`, the model reads every instruction but the `Advance` the same way:
    at every other index, over any accounts `st`, `toIx` gives the same `Ix` (a
    `Passthrough`'s signers included), or both transactions have no instruction there. -/
theorem EqExceptCut.toIx_eq {fp fp' : Option Bytes} {pre post pre' post' : List Instr}
    {adv adv' : Instr} (h : EqExceptCut fp pre adv post fp' pre' adv' post') (st : State)
    {i : Nat} (hi : i ≠ pre.length) :
    (pre ++ adv :: post)[i]?.map (toIx st) = (pre' ++ adv' :: post')[i]?.map (toIx st) := by
  have := h.getElem?_eq hi
  unfold promote at this
  rw [List.getElem?_map, List.getElem?_map] at this
  have := congrArg (Option.map (toIx st)) this
  simpa only [Option.map_map, Function.comp_def, toIx_promote] using this

/-! ## The message determines the transaction

The message is SHA-256 of the preimage, so the same holds of it as long as SHA-256 has no
collision between the two preimages: `NoCollisionOn` over exactly those two inputs, which the
two transactions' `Advance`s hash. -/

/-- Two transactions that agree on all of `EqExceptCut` have the same message, whatever the
    hash. -/
theorem advanceMessage_eq_of_eqExceptCut (C : Crypto) {fp fp' : Option Bytes}
    {pre post pre' post' : List Instr} {adv adv' : Instr}
    (hw : WellFormed (pre ++ adv :: post)) (hw' : WellFormed (pre' ++ adv' :: post'))
    (h9 : 1 + validUntilLen ≤ adv.data.length) (h9' : 1 + validUntilLen ≤ adv'.data.length)
    (h : EqExceptCut fp pre adv post fp' pre' adv' post') :
    advanceMessage C fp pre adv post = advanceMessage C fp' pre' adv' post' :=
  congrArg C.hash ((preimage_eq_iff hw hw' h9 h9').mpr h)

/-- **One message, one transaction.** If SHA-256 maps no two different inputs among the two
    transactions' preimages alike, two well-formed transactions whose `Advance`s (each with at
    least a discriminator and `valid_until`) have the same message exactly when they agree on
    all of `EqExceptCut`. (Only the `→` direction uses the assumption on SHA-256: see
    `advanceMessage_eq_of_eqExceptCut`.) -/
theorem advanceMessage_eq_iff (C : Crypto) {fp fp' : Option Bytes}
    {pre post pre' post' : List Instr} {adv adv' : Instr}
    (hw : WellFormed (pre ++ adv :: post)) (hw' : WellFormed (pre' ++ adv' :: post'))
    (h9 : 1 + validUntilLen ≤ adv.data.length) (h9' : 1 + validUntilLen ≤ adv'.data.length)
    (hnc : NoCollisionOn C.hash [preimage fp pre adv post, preimage fp' pre' adv' post']) :
    advanceMessage C fp pre adv post = advanceMessage C fp' pre' adv' post' ↔
      EqExceptCut fp pre adv post fp' pre' adv' post' := by
  rw [← preimage_eq_iff hw hw' h9 h9']
  exact ⟨hnc _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self),
    congrArg C.hash⟩

/-- The `→` half of `advanceMessage_eq_iff`. -/
theorem advanceMessage_inj (C : Crypto) {fp fp' : Option Bytes}
    {pre post pre' post' : List Instr} {adv adv' : Instr}
    (hw : WellFormed (pre ++ adv :: post)) (hw' : WellFormed (pre' ++ adv' :: post'))
    (h9 : 1 + validUntilLen ≤ adv.data.length) (h9' : 1 + validUntilLen ≤ adv'.data.length)
    (hnc : NoCollisionOn C.hash [preimage fp pre adv post, preimage fp' pre' adv' post'])
    (h : advanceMessage C fp pre adv post = advanceMessage C fp' pre' adv' post') :
    EqExceptCut fp pre adv post fp' pre' adv' post' :=
  (advanceMessage_eq_iff C hw hw' h9 h9' hnc).mp h

/-- **The message fixes every other instruction, the `Passthrough` included.** Under the
    hypotheses of `advanceMessage_inj`, two transactions with one message have, at every
    index but the `Advance`'s, the same instruction with the same flags (or none in both),
    and the `Advance` at the same index. -/
theorem advanceMessage_fixes_others (C : Crypto) {fp fp' : Option Bytes}
    {pre post pre' post' : List Instr} {adv adv' : Instr}
    (hw : WellFormed (pre ++ adv :: post)) (hw' : WellFormed (pre' ++ adv' :: post'))
    (h9 : 1 + validUntilLen ≤ adv.data.length) (h9' : 1 + validUntilLen ≤ adv'.data.length)
    (hnc : NoCollisionOn C.hash [preimage fp pre adv post, preimage fp' pre' adv' post'])
    (h : advanceMessage C fp pre adv post = advanceMessage C fp' pre' adv' post') :
    pre.length = pre'.length ∧ ∀ i, i ≠ pre.length →
      (promote fp (pre ++ adv :: post))[i]? = (promote fp' (pre' ++ adv' :: post'))[i]? :=
  have he := advanceMessage_inj C hw hw' h9 h9' hnc h
  ⟨he.index, fun _ hi => he.getElem?_eq hi⟩

/-- **The model reads every other instruction the same way.** Under the hypotheses of
    `advanceMessage_inj`, at every index but the `Advance`'s, `toIx st` reads the two
    transactions' instructions into the same `Ix`, whatever the accounts `st`: a
    `Passthrough` with the same signers, another `Advance` with the same `valid_until` and
    entries, `other`, or a rejection in both. -/
theorem advanceMessage_fixes_toIx (C : Crypto) (st : State) {fp fp' : Option Bytes}
    {pre post pre' post' : List Instr} {adv adv' : Instr}
    (hw : WellFormed (pre ++ adv :: post)) (hw' : WellFormed (pre' ++ adv' :: post'))
    (h9 : 1 + validUntilLen ≤ adv.data.length) (h9' : 1 + validUntilLen ≤ adv'.data.length)
    (hnc : NoCollisionOn C.hash [preimage fp pre adv post, preimage fp' pre' adv' post'])
    (h : advanceMessage C fp pre adv post = advanceMessage C fp' pre' adv' post') {i : Nat}
    (hi : i ≠ pre.length) :
    (pre ++ adv :: post)[i]?.map (toIx st) = (pre' ++ adv' :: post')[i]?.map (toIx st) :=
  (advanceMessage_inj C hw hw' h9 h9' hnc h).toIx_eq st hi

/-- **One signer's digest fixes its transaction, as far as the sysvar holds it.** A signer of
    the first transaction's `Advance` signs `"vector:" ‖ digestOf C m nonce addr nextKey`, where
    `m` is that `Advance`'s message. Suppose the program computes the same digest for an entry
    of the second transaction's `Advance`, from that `Advance`'s message `m'` and the entry's
    `nonce'`, `addr'` and `nextKey'`. (`Binding.signed_digest_fixes_transaction` gets that
    equality from a signature the program verified, under the hypothesis that the verification
    is no forgery.) Suppose also that SHA-256 outputs 32 bytes, that it maps no two different
    inputs among the four hashed here alike (the two preimages and the two digest inputs), and
    that the two nonces have one length and the two addresses one length (32 bytes each in the
    program). Then the entry has the same nonce, address and next key, and the two transactions
    agree on all of `EqExceptCut`. What the sysvar does not hold stays free, the other signers'
    next keys included (see the header). -/
theorem digestOf_fixes_transaction (C : Crypto) (h32 : ∀ x, (C.hash x).length = 32)
    {fp fp' : Option Bytes} {pre post pre' post' : List Instr} {adv adv' : Instr}
    {nonce nonce' addr addr' nextKey nextKey' : Bytes}
    (hw : WellFormed (pre ++ adv :: post)) (hw' : WellFormed (pre' ++ adv' :: post'))
    (h9 : 1 + validUntilLen ≤ adv.data.length) (h9' : 1 + validUntilLen ≤ adv'.data.length)
    (hn : nonce.length = nonce'.length) (ha : addr.length = addr'.length)
    (hnc : NoCollisionOn C.hash
      [preimage fp pre adv post, preimage fp' pre' adv' post',
        advanceMessage C fp pre adv post ++ nonce ++ addr ++ nextKey,
        advanceMessage C fp' pre' adv' post' ++ nonce' ++ addr' ++ nextKey'])
    (h : digestOf C (advanceMessage C fp pre adv post) nonce addr nextKey =
      digestOf C (advanceMessage C fp' pre' adv' post') nonce' addr' nextKey') :
    nonce = nonce' ∧ addr = addr' ∧ nextKey = nextKey' ∧
      EqExceptCut fp pre adv post fp' pre' adv' post' := by
  have hx := hnc _ (by simp) _ (by simp) h
  simp only [List.append_assoc] at hx
  obtain ⟨hm, hx⟩ := List.append_inj hx (by simp only [advanceMessage, h32])
  obtain ⟨hnonce, hx⟩ := List.append_inj hx hn
  obtain ⟨haddr, hkey⟩ := List.append_inj hx ha
  refine ⟨hnonce, haddr, hkey, preimage_inj hw hw' h9 h9' ?_⟩
  exact hnc _ (by simp) _ (by simp) hm

/-! ## Examples

Checked by the kernel (`decide`), on a small transaction shaped like an `Advance` and a
withdrawal after it: the hypotheses above hold of it, and the bytes do change when a relayer
changes what the signer approved. -/

namespace Example

/-- A 32-byte address. -/
def key (b : UInt8) : Bytes := List.replicate 32 b

/-- An `Advance` for the vector `key 1`, laid out as `advanceIx` lays one out, with
    program `key 9`: the vector, then the sysvar (`key 8` here); data
    `[0, valid_until = 0 (8 bytes), sig]`. -/
def adv (sig : Bytes) : Instr :=
  ⟨key 9, [⟨key 1, false, true⟩, ⟨key 8, false, false⟩], 0 :: List.replicate 8 0 ++ sig⟩

/-- An instruction after it, laid out as `withdrawIx (key 1) (key 2) lamports` lays one
    out, with program `key 9`. -/
def after (lamports : UInt8) : Instr :=
  ⟨key 9, [⟨key 1, false, true⟩, ⟨key 2, false, true⟩], [3, lamports, 0, 0, 0, 0, 0, 0, 0]⟩

-- The transaction meets `preimage_eq_iff`'s hypotheses.
example : WellFormed ([] ++ adv [7, 7, 7] :: [after 100]) := by decide

-- A relayer who changes the amount changes the bytes hashed, as `preimage_eq_iff` says.
example : preimage none [] (adv [7, 7, 7]) [after 100] ≠
    preimage none [] (adv [7, 7, 7]) [after 101] := by
  rw [Ne, preimage_eq_iff (by decide) (by decide) (by decide) (by decide)]
  exact fun h => absurd h.after (by decide)

-- Other signature bytes of the same length leave them as they are (`preimage_ignores_cut`).
example : preimage none [] (adv [7, 7, 7]) [after 100] =
    preimage none [] (adv [1, 2, 3]) [after 100] := by decide

-- So does another fee payer, if neither is in any instruction: the fee payer is not among
-- the bytes, only the flags it gives (`preimage_feePayer_unlisted` in general).
example : preimage (some (key 5)) [] (adv [7, 7, 7]) [after 100] =
    preimage (some (key 6)) [] (adv [7, 7, 7]) [after 100] := by decide

-- A fee payer that an instruction lists makes it a signer there, which the bytes show.
example : preimage (some (key 2)) [] (adv [7, 7, 7]) [after 100] ≠
    preimage none [] (adv [7, 7, 7]) [after 100] := by decide

end Example

end VectorModel.Sysvar

/-
  VectorModel.Model: a model of Blueshift's Vector program
  (https://github.com/blueshift-gg/vector, commit f806f6c, MIT).

  Vector lets a Solana account be controlled by a key Solana doesn't verify natively
  (Ed25519, secp256k1, EIP-191, Falcon-512, ML-DSA-44, Winternitz, XMSS). Each account
  holds a nonce. `Advance` checks a signature over

      digest = SHA256(message ‖ nonce ‖ address ‖ next_key)

  and installs that digest as the next nonce. `Passthrough` then acts for the account,
  but only if the transaction's first `Advance` listed it.

  Rust paths below are in Blueshift's Vector at f806f6c. Those starting with `tests/` or
  `crates/`, and `Readme.md`, are relative to the repository root; the instruction handlers
  (`advance.rs`, `close.rs`, `initialize.rs`, `initialize_nonce.rs`, `passthrough.rs`,
  `withdraw.rs`) are in `programs/vector/src/instructions/`; every other `.rs` path is in
  `programs/vector/src/`.

  ## What this file models

  * `Advance` (`instructions/advance.rs`): the expiry check, then one loop iteration per
    listed signer (`advanceEntry`), each running its scheme's step (`scheme.rs:142-163`,
    `schemes/*.rs`) over the vector's own nonce or over one of its nonce accounts.
  * The authorization half of `Passthrough` (`instructions/passthrough.rs`): the signer
    count, and that the transaction's first `Advance` comes earlier and lists every signer.
  * A transaction: its top-level instructions, run in order, atomically (`execTx`).

  ## What it leaves out or abstracts, precisely

  * **Cryptography is a parameter** (`Crypto`): see its docstring for what each field
    stands for. A theorem assumes about `hash`, `verify` and `leaf` only what its own
    hypotheses say (`VectorModel/Chain.lean`'s `NoCollisionOn`, for one). Reading
    `verify … = true` as "the key's holder signed this" is an assumption, never a property of
    `verify` in any proof: `VectorModel/Bridge.lean` states it as an explicit hypothesis about
    a run's own verifications (`RunSignedOnly`), which a real scheme can meet.

  * **`message` is one value for the whole transaction: the first `Advance`'s message.**
    The program computes a message per `Advance`, from the instructions sysvar: the SHA-256
    of the sysvar's bytes with that `Advance`'s own next keys and signatures cut out
    (`advance.rs:107, 144-166`). So two `Advance`s of one transaction have different
    messages. `execTx` instead hands one `message` to every `Advance`; it stands for the
    message of the transaction's first `Advance`, the one `Passthrough` relies on
    (`passthrough.rs:146-153`). `VectorModel.Sysvar.advanceMessage` computes that message
    from a transaction's bytes, and `VectorFixtures.lean` checks it against Blueshift's test
    vector. Nothing in this file or in `VectorModel/Theorems.lean` links the two: every
    theorem there holds for every `message`, and none says which bytes `message` covers.
    `VectorModel/Binding.lean` does: `execRaw` runs a transaction given as bytes with the
    message the program computes for its first `Advance`, and `passthrough_binds_transaction`
    says what a signature verified over it binds.

  * **The account lifecycle is not modelled here.** `Initialize` (discriminator 2),
    `Withdraw` (3), `Close` (4) and `InitializeNonce` (5) do not appear: `State` never gains
    or loses an account and has no lamports. They are modelled separately, in
    `VectorModel/Lifecycle.lean`. So the theorems built on this file describe runs in which no
    account is created, emptied, closed or created again, and cannot express anything across
    two lives of one address.

  * **`Ix.other` must not be read as "Vector doesn't run it".** It is any instruction the
    model does not interpret: another program's, or one of Vector's own lifecycle
    instructions (`VectorModel.Sysvar.toIx` maps Vector's discriminators 2 to 5 to
    `.other`). The model lets it succeed and leaves its effects out.

  * **`Advance` and `Passthrough` run only at the top level** (`top_level_only`,
    `instructions/mod.rs:21-37`, called at `advance.rs:74` and `passthrough.rs:69`), and the
    instructions sysvar lists only top-level instructions. So `List Ix` is the transaction's
    top-level instructions and the model has no CPI. Vector instructions that a
    `Passthrough` reaches by CPI are not in the list, and a `Passthrough`'s sub-instructions
    are not run: a `Passthrough` changes no account here.

  * **`Entry` is the program's parse of an `Advance`**, which is deterministic: after each
    vector account, the next account is its nonce account exactly when it is a nonce
    account (`advance.rs:112`, `NonceAccount::is` at `state.rs:187-190`), and the next key
    and signature are carved from the data by the scheme's lengths (`scheme.rs:152-153`).
    `VectorModel.Sysvar.readEntries` is that parse over a model `State`. The theorems here
    hold for every list of entries, so in particular for the parsed one.

  * **"Listed" is "some entry's vector".** The program accepts a `Passthrough` signer that
    loads as a complete vector account of the program (`passthrough.rs:160`) and whose
    address is any account meta of the first `Advance` (`passthrough.rs:161-165`), which also
    takes in its nonce-account slots and the trailing instructions sysvar. On every
    transaction the program commits, a signer it accepts is some entry's vector:
    - the instructions sysvar is not owned by the program, so it fails the load;
    - a nonce-account slot held, at the `Advance`, an account of the program that is exactly
      72 bytes (`state.rs:187-190`), and no vector account has that length
      (`schemes/mod.rs:24-40`);
    - nothing turns it into a complete vector account before the `Passthrough`: only the
      program can change an account it owns, and its only resize, `Initialize`'s grow,
      first reads a 76-byte header (`initialize.rs:179-187`, `state.rs:110-117`).
    Conversely every entry's vector is an account meta of the first `Advance`, and it still
    loads as a complete vector account at the `Passthrough`, since grow refuses a complete
    account (`initialize.rs:184-186`). So on those transactions the two checks agree. This
    argument is not formalized.

  * **Numbers are `Nat`.** The program compares u64 slots and u32 XMSS leaves; every value
    those comparisons see fits its type, where `Nat` and machine comparison agree, and XMSS's
    `checked_add(1)` overflows only at a leaf far above 256, which fails either way
    (`schemes/xmss.rs:50-54`).

  * **Errors.** `Err` names why the model rejects, but neither the error codes nor the
    order of the checks are the program's. For example `advance` checks the expiry before
    the entry count, while the program counts accounts first (`advance.rs:76-83`, then
    `97-106`), and per entry the program checks the nonce account before the vector
    account (`advance.rs:117-123`). Every theorem is about success (`= .ok _`), which needs
    every check to pass, whatever their order.

  * **The model accepts more than the program**, which a theorem of the form "if the model
    commits, then …" tolerates. It does not check: that the instructions sysvar is where
    it belongs, that accounts are writable, signature lengths and leftover `Advance` data
    (both in `Sysvar.readEntries` instead), a Falcon-512 or ML-DSA-44 key that fails to
    parse (`schemes/falcon512.rs:45-46`, `schemes/mldsa44.rs:53-54`), a `Passthrough`'s
    `Signs` bytes (`passthrough.rs:193-200`) and leftover data or accounts
    (`passthrough.rs:134-136`), or anything its sub-instructions do. `.other` always
    succeeds. Several `Advance`s of one transaction can all succeed over the one `message`;
    in the program at most one can, since each one's message covers the others' signatures
    (`passthrough.rs:35-36`, argued cryptographically in `Readme.md:162`, not proven here).

  * **The model accepts less than the program** where an instruction before an `Advance`
    creates an account the `Advance` reads, e.g. `[Initialize V, Advance V, Passthrough V]`:
    the model finds no vector account and fails, while the program can commit it. No
    theorem here says anything about such transactions.
-/

namespace VectorModel

abbrev Bytes := List UInt8

/-! ## Signing schemes (`schemes/`) -/

inductive Scheme where
  | ed25519 | eip191 | secp256k1 | falcon512 | mldsa44 | winternitz | xmss
  deriving DecidableEq, Repr

namespace Scheme

/-- `SigningScheme::ID`: the scheme byte stored in the account header and used as a seed of
    the vector account's address (`scheme.rs:46-47`, `initialize.rs:93-95`). -/
def id : Scheme → Nat
  | ed25519 => 1 | eip191 => 2 | secp256k1 => 3 | falcon512 => 4
  | mldsa44 => 5 | winternitz => 6 | xmss => 7

/-- The model's copy of `schemes::scheme` (`schemes/mod.rs:42-57`), the byte-to-scheme
    lookup table: bytes 1 to 7 name the seven schemes, every other byte (0 included) none.
    The model's accounts carry a `Scheme` directly, so its semantics never consults this
    table; `VectorFixtures` uses it to read the fixture. -/
def ofId : Nat → Option Scheme
  | 1 => some ed25519 | 2 => some eip191 | 3 => some secp256k1 | 4 => some falcon512
  | 5 => some mldsa44 | 6 => some winternitz | 7 => some xmss | _ => none

/-- Whether the scheme's key changes on `Advance`: Winternitz and XMSS, whose `NextKey` is a
    41-byte key. Every other scheme's `NextKey` is empty and its `advance` only verifies
    (`schemes/{ed25519,eip191,secp256k1,falcon512,mldsa44}.rs`). The program tests this as
    `next_key_len != 0` (`initialize_nonce.rs:58`, `close.rs:77`, `withdraw.rs:62`). -/
def rotates : Scheme → Bool
  | winternitz | xmss => true
  | _ => false

/-- Length of `SigningScheme::NextKey` (`scheme.rs:55-57`): a 41-byte key for the rotating
    schemes, nothing for the others. -/
def nextKeyLen (s : Scheme) : Nat := if s.rotates then 41 else 0

end Scheme

/-- Leaves in a height-8 XMSS tree (`solana_xmss::LEAVES`, used at `schemes/xmss.rs:53`). -/
def leaves : Nat := 256

/-- What the model takes from cryptography. Every field is an arbitrary function, and no
    theorem assumes anything about it beyond what its own hypotheses say.

    * `hash` stands for SHA-256 (`solana_nostd_sha256`). No definition here assumes anything
      about it; theorems that need more state it as hypotheses, as `VectorModel/Chain.lean`
      does with 32-byte outputs and `NoCollisionOn` for the inputs a run actually hashes.
    * `verify s key msg sig` stands for scheme `s`'s verifier, applied by the program to the
      39 bytes `msg = signed digest` (`Readme.md:144`): Ed25519, Falcon-512 and ML-DSA-44
      verify those bytes; secp256k1 verifies ECDSA over their SHA-256
      (`schemes/secp256k1.rs:30-39`); EIP-191 recovers a key from
      `keccak256("\x19Ethereum Signed Message:\n39" ‖ msg)` (`schemes/eip191.rs:29-45`);
      Winternitz and XMSS verify over `SHA256(msg)` (`schemes/winternitz.rs:35-37`,
      `schemes/xmss.rs:42-44`). The model folds each pre-hash into `verify`.
      Signatures are malleable: EIP-191 reads the recovery id as `v % 27`
      (`schemes/eip191.rs:38`, `tests/secp256k1_edge.rs:440-445`), and secp256k1 and EIP-191
      accept the high-S twin of a signature (`schemes/eip191.rs:48-50`,
      `tests/secp256k1_edge.rs:126-139`). So several byte strings can verify for one key and
      message. Nothing in this model relies on a signature being unique: a digest does not
      cover the signature over it, and an `Advance`'s message leaves out that `Advance`'s own
      next keys and signatures (`VectorModel.Sysvar.preimage_eq`).
    * `leaf sig` stands for solana-xmss's `Signature::leaf()`, the big-endian u32 in the
      signature's first 4 bytes (`tests/xmss.rs:390-391`). Like the program
      (`schemes/xmss.rs:16-17`), the leaf counter's guarantees are only meaningful if the
      XMSS verifier checks the signature at that same leaf; the model does not state or need
      this for its theorems, which hold for every `leaf`. Nor does it assume that `verify`
      rejects a leaf of 256 or more, which the real verifier does
      (`tests/xmss.rs:185-191`). -/
structure Crypto where
  hash : Bytes → Bytes
  verify : Scheme → Bytes → Bytes → Bytes → Bool
  leaf : Bytes → Nat

/-- `SIGNED_PREFIX` (`scheme.rs:11-14`): a key never signs a bare digest, only
    `"vector:" ‖ digest`. No proof depends on these bytes (`signed` is injective for any prefix,
    `Bridge.signed_injective`); where the prefix matters is stated in
    `Bridge.signed_input_mem_multi`. -/
def signedPrefix : Bytes := "vector:".toUTF8.toList

/-- `signedPrefix` is the seven bytes `76 65 63 74 6f 72 3a` (`scheme.rs:14`). (The kernel
    reduces `String.toUTF8`: `decide +kernel`.) -/
theorem signedPrefix_eq : signedPrefix = [0x76, 0x65, 0x63, 0x74, 0x6f, 0x72, 0x3a] := by
  decide +kernel

/-- `scheme::signed` (`scheme.rs:19-26`): what a key signs for `digest`. -/
def signed (digest : Bytes) : Bytes := signedPrefix ++ digest

/-! ## Accounts (`state.rs`) -/

/-- A vector account (`state.rs:23-56`, then the scheme's identity): the header fields
    `Advance` reads or writes, plus the identity a scheme verifies against. The header's
    `seed`, `bump` and `system_bump` are left out: they fix the account's address and its
    system PDA (`initialize.rs:93-98, 160-171`), which the model does not derive. -/
structure VectorAcct where
  scheme : Scheme
  /-- What the next signature over the account's own nonce must be made over (header
      offset 0). -/
  nonce : Bytes
  /-- The scheme's identity: the key that verifies the next signature (for Falcon-512 and
      ML-DSA-44 the program stores it prepared; the model does not tell the two apart).
      Winternitz and XMSS replace it; the others never do. -/
  key : Bytes
  /-- XMSS only: the lowest leaf that may sign next (`schemes/xmss.rs:16-18`). -/
  nextLeaf : Nat
  /-- The slot the account was created in (header offset 64). Nothing in this file reads
      it: `Close`'s check on it (`close.rs:73`) is not modelled here. -/
  created : Nat

/-- A nonce account (`state.rs:146-173`): one more hash chain for one vector, so several of
    its transactions can be in flight at once. -/
structure NonceAcct where
  /-- The chain's current link (offset 0). -/
  nonce : Bytes
  /-- The vector account whose key signs over this nonce (offset 32). -/
  vector : Bytes
  /-- The slot it was created in (offset 64). `Advance` refuses it in that slot
      (`state.rs:212-214`). -/
  created : Nat

/-- The program tells account kinds apart by owner and length. A complete vector account is
    the program's, with data exactly as long as its header's scheme says
    (`VectorAccount::scheme`, `state.rs:87-97`); a nonce account is the program's and exactly
    72 bytes (`NonceAccount::is`, `state.rs:187-190`); no vector account is 72 bytes
    (`schemes/mod.rs:24-40`). Everything else, an account of another program or a vector
    account that is still growing included, is `other`. -/
inductive Acct where
  | vector (v : VectorAcct)
  | nonce (n : NonceAcct)
  | other

/-- The accounts a transaction sees, by address. Every address maps to some `Acct`, and no
    instruction in this file adds or removes one (see the header). -/
structure State where
  acct : Bytes → Acct

def State.set (st : State) (a : Bytes) (x : Acct) : State :=
  ⟨fun b => if b = a then x else st.acct b⟩

/-! ## Advance (`instructions/advance.rs`) -/

/-- One signer of an `Advance`, as the program parses it (`advance.rs:110-123`, see the
    header): a vector account, optionally followed by one of its nonce accounts, and the next
    key and signature the program carves from the instruction data. -/
structure Entry where
  vector : Bytes
  nonceAcct : Option Bytes
  nextKey : Bytes
  sig : Bytes

/-- Why the model rejects. The names follow the program's errors (`error.rs`, and
    `ProgramError`'s: `badSignature` is `MissingRequiredSignature`), but which error the model
    reports, and in which order it checks, are not the program's (see the header).
    `notAdvanced` also covers a `Passthrough` with no signers or more than 16, which the
    program rejects with `NotEnoughAccountKeys` or `InvalidArgument`. -/
inductive Err where
  | expired | notEnoughAccounts | invalidAccount | invalidData
  | foreignNonce | freshNonce
  | badSignature | keyReused | leafUsed | treeExhausted
  | notAdvanced
  deriving DecidableEq, Repr

/-- `SHA256(message ‖ nonce ‖ address ‖ next_key)` (`scheme.rs:155`): the digest a signer
    signs, and the next nonce of whatever it signed over. -/
def digestOf (C : Crypto) (message nonce addr nextKey : Bytes) : Bytes :=
  C.hash (message ++ nonce ++ addr ++ nextKey)

/-- `NonceAccount::signed` (`state.rs:218-221`): over a nonce account, the digest takes
    `SHA256(nonce account's nonce ‖ vector's nonce)` in place of a nonce. -/
def signedNonce (C : Crypto) (naNonce vNonce : Bytes) : Bytes :=
  C.hash (naNonce ++ vNonce)

/-- `SigningScheme::advance` for each scheme: verify the signature over `msg` with the
    current key, then take the next key. -/
def schemeAdvance (C : Crypto) (v : VectorAcct) (msg nextKey sig : Bytes) :
    Except Err VectorAcct :=
  match v.scheme with
  | .winternitz =>
    -- `schemes/winternitz.rs:29-43`: verify, then refuse the key that just signed as the
    -- next key, and take the next key. Nothing compares it with earlier keys
    -- (`Readme.md:125`).
    if C.verify .winternitz v.key msg sig then
      if nextKey = v.key then .error .keyReused
      else .ok { v with key := nextKey }
    else .error .badSignature
  | .xmss =>
    -- `schemes/xmss.rs:33-58`: refuse a leaf below the counter, verify, then either take a
    -- new key and restart the counter at 0, or keep the key and move the counter just past
    -- the leaf that signed, which must leave it below `leaves`.
    if C.leaf sig < v.nextLeaf then .error .leafUsed
    else if C.verify .xmss v.key msg sig then
      if nextKey ≠ v.key then .ok { v with key := nextKey, nextLeaf := 0 }
      else if C.leaf sig + 1 < leaves then .ok { v with nextLeaf := C.leaf sig + 1 }
      else .error .treeExhausted
    else .error .badSignature
  | s =>
    -- Ed25519, EIP-191, secp256k1, Falcon-512, ML-DSA-44: verify only.
    if C.verify s v.key msg sig then .ok v else .error .badSignature

/-- One signer of an `Advance`: one iteration of the loop in `Advance::process`
    (`advance.rs:110-133`).
    * With no nonce account, the scheme step is over the vector's own nonce, and the digest
      becomes the vector's next nonce (`advance.rs:130-132`, `scheme.rs:155-161`).
    * With a nonce account, it must be a nonce account of this vector, past the slot it was
      created in (`NonceAccount::borrow`, `state.rs:203-216`); the scheme step is over
      `signedNonce`, and the digest becomes the nonce account's next nonce, while the vector
      keeps its own (`advance.rs:125-129`).

    The next-key length check stands for the program carving exactly `next_key_len` bytes
    (`scheme.rs:152`), so it never fails on a parsed entry (see `Entry`). -/
def advanceEntry (C : Crypto) (message : Bytes) (slot : Nat) (st : State) (e : Entry) :
    Except Err State :=
  match st.acct e.vector with
  | .vector v =>
    if e.nextKey.length ≠ v.scheme.nextKeyLen then .error .invalidData else
    match e.nonceAcct with
    | none =>
      -- Over the vector's own nonce: the digest becomes its next nonce.
      let d := digestOf C message v.nonce e.vector e.nextKey
      match schemeAdvance C v (signed d) e.nextKey e.sig with
      | .ok v' => .ok (st.set e.vector (.vector { v' with nonce := d }))
      | .error err => .error err
    | some na =>
      match st.acct na with
      | .nonce n =>
        if n.vector ≠ e.vector then .error .foreignNonce
        else if slot ≤ n.created then .error .freshNonce
        else
          -- Over a nonce account: the nonce account's nonce moves, the vector's doesn't.
          let d := digestOf C message (signedNonce C n.nonce v.nonce) e.vector e.nextKey
          match schemeAdvance C v (signed d) e.nextKey e.sig with
          | .ok v' => .ok ((st.set e.vector (.vector v')).set na (.nonce { n with nonce := d }))
          | .error err => .error err
      | _ => .error .invalidAccount
  | _ => .error .invalidAccount

/-- `Advance` (`advance.rs:70-141`): refuse an `Advance` past its `valid_until`
    (`advance.rs:103-106`) or with no signer (`advance.rs:81-83`), then run every entry in
    order. An account listed twice is advanced twice, the second time against what the
    first stored (`advance.rs:39-40`). `message` is given (see the header). -/
def advance (C : Crypto) (slot validUntil : Nat) (message : Bytes) (entries : List Entry)
    (st : State) : Except Err State :=
  if validUntil < slot then .error .expired
  else if entries.isEmpty then .error .notEnoughAccounts
  else entries.foldlM (advanceEntry C message slot) st

/-! ## Transactions and Passthrough (`instructions/passthrough.rs`) -/

/-- A transaction's top-level instructions, as far as the model interprets them (see the
    header). -/
inductive Ix where
  /-- An `Advance` (Vector's discriminator 0): its `valid_until` and its parsed signers. -/
  | advance (validUntil : Nat) (entries : List Entry)
  /-- A `Passthrough` (Vector's discriminator 1), acting for each listed vector account.
      Only its authorization is modelled: it changes no account here. -/
  | passthrough (signers : List Bytes)
  /-- Any instruction the model does not interpret: another program's, or Vector's own
      `Initialize`, `Withdraw`, `Close` or `InitializeNonce` (`Sysvar.toIx` maps
      discriminators 2 to 5 here). It always succeeds and changes nothing in the model,
      which is not to say the program doesn't run it (see the header). -/
  | other

/-- The entries of the first `Advance` in a list of instructions. `Passthrough::headers`
    looks for the first instruction before itself with Vector's program id and
    discriminator 0 (`passthrough.rs:146-153`). -/
def firstAdvance : List Ix → Option (List Entry)
  | [] => none
  | .advance _ es :: _ => some es
  | _ :: rest => firstAdvance rest

/-- `MAX_SIGNERS` (`passthrough.rs:17-19`): the most signers one `Passthrough` takes. -/
def maxSigners : Nat := 16

/-- `Passthrough`'s checks on its signers, given the instructions `before` it:
    * at least one signer (`passthrough.rs:84-86`, `NotEnoughAccountKeys`);
    * at most `maxSigners`: `process` collects the signers' headers into a 16-slot buffer,
      and `fill` fails past it (`passthrough.rs:101-103, 317-333`, `InvalidArgument`);
    * an `Advance` comes earlier, and the first one lists every signer
      (`passthrough.rs:142-176`, `NotAdvanced`).

    "Lists" is "some entry's vector"; the header explains why, on the transactions the
    program commits, that agrees with the program's check. -/
def passthroughAuthorized (before : List Ix) (signers : List Bytes) : Bool :=
  !signers.isEmpty && decide (signers.length ≤ maxSigners) &&
    match firstAdvance before with
    | none => false
    | some es => signers.all fun a => es.any fun e => e.vector = a

/-- Run one instruction. `ixs` is the whole transaction and `p` this instruction's index: a
    `Passthrough` at `p` looks at the instructions before it, `ixs.take p`
    (`passthrough.rs:147` searches the indices below `load_current_index`). A `Passthrough`
    and `.other` change no account here (see the header). -/
def execIx (C : Crypto) (slot : Nat) (message : Bytes) (ixs : List Ix) (p : Nat)
    (st : State) : Ix → Except Err State
  | .advance vu es => advance C slot vu message es st
  | .passthrough signers =>
    if passthroughAuthorized (ixs.take p) signers then .ok st else .error .notAdvanced
  | .other => .ok st

/-- Run the instructions `rest` of the transaction `ixs`, the first of them at index `p`,
    from the state `st`, stopping at the first error. -/
def execFrom (C : Crypto) (slot : Nat) (message : Bytes) (ixs : List Ix) :
    Nat → List Ix → State → Except Err State
  | _, [], st => .ok st
  | p, ix :: rest, st =>
    match execIx C slot message ixs p st ix with
    | .ok st' => execFrom C slot message ixs (p + 1) rest st'
    | .error err => .error err

/-- Run a whole transaction in slot `slot`, from its first instruction. Solana transactions
    are atomic: the first error aborts all of it, and none of its effects land. -/
def execTx (C : Crypto) (slot : Nat) (message : Bytes) (ixs : List Ix) (st : State) :
    Except Err State :=
  execFrom C slot message ixs 0 ixs st

end VectorModel

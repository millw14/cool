/-
  vector-fixtures: checks that the model's definitions reproduce Blueshift's test vectors,
  byte for byte: the message and every signer's digest of one transaction that Blueshift's
  SDK built, and each signer's digest in a one-signer variant of it.

  `VectorModel/fixtures/vectors.json` is a verbatim copy of `fixtures/vectors.json` from
  https://github.com/blueshift-gg/vector at commit f806f6c (MIT License, Copyright (c) 2026
  Blueshift Labs Limited; the license is beside it in `VectorModel/fixtures/LICENSE`).
  Blueshift's `tests/vectors.rs` wrote it with the Rust SDK (`vector_core`) and reference
  signers: one `Advance` signed by all seven schemes, the Ed25519 one over a nonce account,
  with an expiry, then a `Passthrough` that withdraws for the Ed25519 account
  (`tests/vectors.rs:91-102,124-169`). Its `message` is what the SDK's `advance_message`
  (`crates/core/src/digest.rs:47-108`) computed for that transaction, and each `aloneDigest`
  is the SDK's digest for the signer alone in an `Advance` that never expires, before the
  same `Passthrough` (`tests/vectors.rs:146-167`).

  What passing establishes, for those transactions: the model's `Sysvar.advanceMessage` gives
  the fixture's message, and with it the model's `digestOf` and `signedNonce` give every
  digest the fixture records; `VectorModel.Sysvar`'s copies of the SDK's builders give the
  fixture's instructions; `findVectorPda` and `findSystemPda` give its addresses; the
  model's reading of the instructions (`toIx`) and its run of them (`execTx`) move every
  account to the digest the fixture records, with the XMSS leaf counter moving past the leaf
  its signature names; `VectorModel.Binding.execRaw`, the run from the bytes with the message
  computed from them, succeeds on the fixture's transaction, so the hypotheses of
  `Binding.passthrough_requires_signature_raw` hold there; and `signedPrefix` is the seven bytes
  of `"vector:"`. What it does not establish: anything about other transactions (every
  `Advance` here is at index 0, with the same one instruction after it); anything the program
  computes on chain, since nothing here runs it (Blueshift's test verifies the signatures
  offline with the program's own scheme code, through `vector_core::verify_advance`:
  `tests/vectors.rs:349-372`, `crates/core/src/verify.rs:1-3`); and no theorem refers to the
  fixture. The theorems about every transaction's bytes are in `VectorModel.Sysvar`; the
  only check here that touches them is that the fixture's transaction meets their
  `WellFormed` hypothesis.

  Every hash is lean-svm's SHA-256 (`LeanSVM.Sha256.hash`). No signature is checked here: the
  model takes verification as a parameter, which below is a table of the fixture's
  signatures.

  Run from the repository root: `lake exe vector-fixtures [path to vectors.json]`. It
  prints PASS or FAIL for each check and exits with 1 if any fails.
-/
import Lean.Data.Json
import LeanSVM.Sha256
import VectorModel

open Lean (Json)
open VectorModel VectorModel.Sysvar

/-! ## The fixture -/

/-- One signer of the fixture's `Advance`, with everything the fixture says about it. -/
structure Signer where
  scheme : Scheme
  identity : Bytes
  vector : Bytes
  bump : Nat
  seed : Bytes
  systemPda : Bytes
  nonce : Bytes
  nextKey : Bytes
  signedOver : Bytes
  digest : Bytes
  aloneDigest : Bytes
  signature : Bytes

structure Fixture where
  validUntil : Nat
  feePayer : Bytes
  nonceAccount : Bytes
  nonceAccountNonce : Bytes
  passthrough : Instr
  advance : Instr
  message : Bytes
  signers : List Signer

namespace Read

def get (j : Json) (k : String) : Except String Json :=
  (j.getObjVal? k).mapError (s!"{k}: " ++ ·)

def str (j : Json) (k : String) : Except String String := do
  ((← get j k).getStr?).mapError (s!"{k}: " ++ ·)

def nat (j : Json) (k : String) : Except String Nat := do
  ((← get j k).getNat?).mapError (s!"{k}: " ++ ·)

def bool (j : Json) (k : String) : Except String Bool := do
  ((← get j k).getBool?).mapError (s!"{k}: " ++ ·)

def hex (j : Json) (k : String) : Except String Bytes := do
  let s ← str j k
  match ofHex s with
  | some b => pure b
  | none => throw s!"{k}: not hex"

def addr (j : Json) (k : String) : Except String Bytes := do
  let s ← str j k
  match address s with
  | some b => pure b
  | none => throw s!"{k}: not a 32-byte base58 address: {s}"

def instr (j : Json) : Except String Instr := do
  let keys ← (← get j "keys").getArr?
  let accounts ← keys.toList.mapM fun k => do
    pure ({ pubkey := ← addr k "pubkey", isSigner := ← bool k "isSigner",
            isWritable := ← bool k "isWritable" } : Meta)
  pure { programId := ← addr j "programId", accounts, data := ← hex j "data" }

def signer (j : Json) : Except String Signer := do
  let id ← nat j "scheme"
  let some scheme := Scheme.ofId id | throw s!"scheme: no scheme {id}"
  pure { scheme, identity := ← hex j "identity", vector := ← addr j "vector",
         bump := ← nat j "bump", seed := ← hex j "seed", systemPda := ← addr j "systemPda",
         nonce := ← hex j "nonce", nextKey := ← hex j "nextKey",
         signedOver := ← hex j "signedOver", digest := ← hex j "digest",
         aloneDigest := ← hex j "aloneDigest", signature := ← hex j "signature" }

def fixture (j : Json) : Except String Fixture := do
  let vu ← str j "validUntil"
  let some validUntil := vu.toNat? | throw s!"validUntil: not a number: {vu}"
  pure { validUntil, feePayer := ← addr j "feePayer", nonceAccount := ← addr j "nonceAccount",
         nonceAccountNonce := ← hex j "nonceAccountNonce",
         passthrough := ← instr (← get j "passthrough"), advance := ← instr (← get j "advance"),
         message := ← hex j "message",
         signers := ← (← (← get j "signers").getArr?).toList.mapM signer }

end Read

/-! ## What the checks compute with -/

/-- lean-svm's SHA-256. The model's `digestOf`, `signedNonce` and `advanceMessage` only
    hash, so nothing here verifies a signature. -/
def sha256 : Crypto where
  hash := LeanSVM.Sha256.hash
  verify _ _ _ _ := false
  leaf := xmssLeaf

/-- SHA-256, and a verifier that accepts exactly the fixture's signatures, each by its
    signer's key over `"vector:" ‖ digest` with that signer's fixture digest. `leaf`, the XMSS
    leaf a signature names, is `xmssLeaf`: the big-endian u32 in its first 4 bytes. -/
def oracle (fx : Fixture) : Crypto where
  hash := LeanSVM.Sha256.hash
  verify s key msg sig := fx.signers.any fun x =>
    x.scheme == s && x.identity == key && x.signature == sig && signed x.digest == msg
  leaf := xmssLeaf

def schemeName : Scheme → String
  | .ed25519 => "ed25519" | .eip191 => "eip191" | .secp256k1 => "secp256k1"
  | .falcon512 => "falcon512" | .mldsa44 => "mldsa44" | .winternitz => "winternitz"
  | .xmss => "xmss"

/-- The account an instruction lists right after `a`. -/
def nextAccount (ix : Instr) (a : Bytes) : Option Bytes :=
  go (ix.accounts.map (·.pubkey))
where
  go : List Bytes → Option Bytes
    | x :: y :: rest => if x == a then some y else go (y :: rest)
    | _ => none

namespace Fixture

variable (fx : Fixture)

/-- Whether `s` signs over the nonce account: the `Advance` lists it right after `s`'s
    vector, which is how the program tells. -/
def overNonceAccount (s : Signer) : Bool := nextAccount fx.advance s.vector == some fx.nonceAccount

/-- What `s` signs over: the nonce account's signed nonce, or its own nonce. -/
def signedOverOf (s : Signer) : Bytes :=
  if fx.overNonceAccount s then signedNonce sha256 fx.nonceAccountNonce s.nonce else s.nonce

/-- The signers as the model's `Entry`s, with signature `sig s`. -/
def entries (sig : Signer → Bytes) : List Entry :=
  fx.signers.map fun s =>
    { vector := s.vector, nextKey := s.nextKey, sig := sig s,
      nonceAcct := if fx.overNonceAccount s then some fx.nonceAccount else none }

/-- The accounts before the transaction: each signer's vector account with its fixture
    nonce and its identity as key, and the nonce account, of the vector it follows. Both
    were created at slot 0. -/
def state : State := ⟨fun a =>
  if a == fx.nonceAccount then
    match fx.signers.find? fx.overNonceAccount with
    | some s => .nonce { nonce := fx.nonceAccountNonce, vector := s.vector, created := 0 }
    | none => .other
  else
    match fx.signers.find? (·.vector == a) with
    | some s => .vector { scheme := s.scheme, nonce := s.nonce, key := s.identity,
                          nextLeaf := 0, created := 0 }
    | none => .other⟩

/-- The message, from the fixture's own `Advance` and `Passthrough`. -/
def computedMessage : Bytes :=
  advanceMessage sha256 (some fx.feePayer) [] fx.advance [fx.passthrough]

end Fixture

/-! ## Checks -/

/-- A named check: `none` if it passes, or what went wrong. -/
structure Check where
  name : String
  failure : Option String

def expect (name : String) (want got : Bytes) : Check :=
  ⟨name, if want == got then none else some s!"fixture {toHex want}, model {toHex got}"⟩

def holds (name : String) (ok : Bool) (why : String) : Check :=
  ⟨name, if ok then none else some why⟩

def pad (n : Nat) (s : String) : String := s.pushn ' ' (n - s.length)

/-- Name a per-signer check: `group  scheme  what`. -/
def named (group : String) (s : Signer) (what : String) : String :=
  s!"{pad 11 group} {pad 10 (schemeName s.scheme)} {what}"

def sameEntry (a b : Entry) : Bool :=
  a.vector == b.vector && a.nonceAcct == b.nonceAcct && a.nextKey == b.nextKey && a.sig == b.sig

/-- What `vectors_are_what_the_program_and_sdk_compute` asserts about the setup, and the
    shape the other checks rely on. -/
def setupChecks (fx : Fixture) : List Check :=
  [ holds "setup       validUntil is 1234567" (fx.validUntil == 1234567) s!"{fx.validUntil}",
    expect "setup       fee payer is [0x0f; 32]" (List.replicate 32 0x0f) fx.feePayer,
    expect "setup       nonce account is [0x0e; 32]" (List.replicate 32 0x0e) fx.nonceAccount,
    expect "setup       nonce account's nonce is [0xee; 32]" (List.replicate 32 0xee)
      fx.nonceAccountNonce,
    holds "setup       signers are Ed25519, EIP-191, secp256k1, Falcon-512, ML-DSA-44, Winternitz, XMSS"
      (fx.signers.map (·.scheme) ==
        [.ed25519, .eip191, .secp256k1, .falcon512, .mldsa44, .winternitz, .xmss])
      (toString (fx.signers.map (schemeName ·.scheme))),
    holds "setup       signer i's nonce is [0x10 + i; 32]"
      ((fx.signers.zip (List.range fx.signers.length)).all fun (s, i) =>
        s.nonce == List.replicate 32 (0x10 + i).toUInt8) "",
    -- `scheme.rs:14`: `SIGNED_PREFIX = b"vector:"`. The oracle below compares against the
    -- model's own `signed`, so this is the one check of the prefix's bytes.
    holds "setup       signedPrefix is the 7 bytes of \"vector:\" (scheme.rs:14)"
      (signedPrefix == [0x76, 0x65, 0x63, 0x74, 0x6f, 0x72, 0x3a]) (toHex signedPrefix),
    holds "setup       the Advance lists the nonce account after the Ed25519 vector only"
      (fx.signers.all fun s => fx.overNonceAccount s == (s.scheme == .ed25519)) "",
    -- `tests/vectors.rs:300-308`: the XMSS key signs at leaf 5 and keeps its key (`:245-246`).
    holds "setup       the XMSS signature names leaf 5 and keeps its key, as vectors.rs signs it"
      ((fx.signers.find? (·.scheme == .xmss)).map (fun s => (xmssLeaf s.signature,
          s.nextKey == s.identity)) == some (5, true))
      s!"{(fx.signers.find? (·.scheme == .xmss)).map (xmssLeaf ·.signature)}" ]

/-- Each signer's seed, what it signs over, its digest in the fixture's `Advance`, and its
    digest when it signs alone (`aloneDigest`). -/
def signerChecks (fx : Fixture) (s : Signer) : List Check :=
  let H := sha256.hash
  let over := if fx.overNonceAccount s then "signedNonce (nonce account's nonce, nonce)"
    else "the account's own nonce"
  -- `advance_vector_digest`: `s` alone in an advance that never expires, signing over its
  -- own nonce, before the same `Passthrough`; zeros for the signature, as the SDK does.
  let alone := advanceIx neverExpires
    [{ vector := s.vector, nonceAcct := none, nextKey := s.nextKey,
       sig := List.replicate (sigLen s.scheme) 0 }]
  let aloneMessage := advanceMessage sha256 (some fx.feePayer) [] alone [fx.passthrough]
  [ expect (named "seed" s "SHA256(identity)") s.seed (H s.identity),
    expect (named "signedOver" s over) s.signedOver (fx.signedOverOf s),
    expect (named "digest" s "digestOf message signedOver vector nextKey") s.digest
      (digestOf sha256 fx.message (fx.signedOverOf s) s.vector s.nextKey),
    expect (named "alone" s "digestOf of its own advance, over its own nonce") s.aloneDigest
      (digestOf sha256 aloneMessage s.nonce s.vector s.nextKey) ]

/-- The fixture's `Passthrough`, as `tests/vectors.rs` builds it: the first signer, Ed25519,
    withdraws 1000 lamports to the fee payer. -/
def Fixture.expectedPassthrough (fx : Fixture) : Option Instr :=
  fx.signers.head?.map fun s₀ => passthroughIx [s₀.vector] [withdrawIx s₀.vector fx.feePayer 1000]

/-- The message, from the fixture's instructions and from the SDK's builders. -/
def messageChecks (fx : Fixture) : List Check :=
  let placeholders :=
    advanceIx fx.validUntil (fx.entries fun s => List.replicate (sigLen s.scheme) 0)
  [ expect "message     SHA256 of the sysvar of [advance, passthrough], next keys and signatures cut"
      fx.message fx.computedMessage,
    expect "message     the same with zero signatures, as advance_message builds it" fx.message
      (advanceMessage sha256 (some fx.feePayer) [] placeholders [fx.passthrough]),
    holds "message     advance is create_multi_advance_instruction (validUntil, signers)"
      (advanceIx fx.validUntil (fx.entries (·.signature)) == fx.advance) "",
    holds "message     passthrough is create_passthrough_instruction (Ed25519, withdraw 1000 to fee payer)"
      (fx.expectedPassthrough == some fx.passthrough) "",
    holds "message     [advance, passthrough] meets preimage_eq_iff's hypotheses (WellFormed, 9+ data bytes)"
      (decide (WellFormed ([] ++ fx.advance :: [fx.passthrough])) &&
        decide (1 + validUntilLen ≤ fx.advance.data.length)) "" ]

/-- The accounts of `s` after the transaction: over its own nonce, the vector holds its digest
    as nonce and its next key; over the nonce account, the nonce account holds the digest and
    the vector is as it was. -/
def advanced (fx : Fixture) (st : State) (s : Signer) : Bool :=
  if fx.overNonceAccount s then
    match st.acct fx.nonceAccount, st.acct s.vector with
    | .nonce n, .vector v => n.nonce == s.digest && v.nonce == s.nonce && v.key == s.identity
    | _, _ => false
  else
    match st.acct s.vector with
    | .vector v => v.nonce == s.digest &&
        v.key == (if s.nextKey.isEmpty then s.identity else s.nextKey)
    | _ => false

/-- The fixture's transaction through the model: the program's reading of its bytes into
    `Ix`, then `execTx` at slot `valid_until`, the last it may land in, with the verifier
    accepting exactly the fixture's signatures. -/
def modelChecks (fx : Fixture) : List Check :=
  let st₀ := fx.state
  match [fx.advance, fx.passthrough].mapM (toIx st₀) with
  | some [.advance vu es, .passthrough ps] =>
    let ixs := [Ix.advance vu es, Ix.passthrough ps]
    let ran := execTx (oracle fx) fx.validUntil fx.computedMessage ixs st₀
    [ holds "model       toIx reads valid_until, each signer's entry and the passthrough's signer"
        (vu == fx.validUntil && es.length == fx.signers.length &&
          (es.zip (fx.entries (·.signature))).all (fun (a, b) => sameEntry a b) &&
          ps == (fx.signers.head?.map (·.vector)).toList) "",
      holds "model       execTx [advance, passthrough] succeeds"
        (match ran with | .ok _ => true | .error _ => false)
        (match ran with | .ok _ => "" | .error e => s!"{repr e}"),
      holds "model       execTx one slot past valid_until fails with expired"
        (match execTx (oracle fx) (fx.validUntil + 1) fx.computedMessage ixs st₀ with
          | .error .expired => true
          | _ => false) "",
      -- `VectorModel.Binding.execRaw`: the same transaction run from its bytes, with the
      -- message the program computes for its first `Advance`.
      expect "model       Binding.txMessage of the bytes is the fixture's message" fx.message
        (Binding.txMessage (oracle fx) (some fx.feePayer) [fx.advance, fx.passthrough] ixs),
      holds "model       Binding.execRaw [advance, passthrough] succeeds"
        (match Binding.execRaw (oracle fx) fx.validUntil (some fx.feePayer)
            [fx.advance, fx.passthrough] st₀ with
          | .ok _ => true
          | .error _ => false) "" ] ++
    fx.signers.map (fun s =>
      holds (named "model" s (if fx.overNonceAccount s then
          "nonce account moves to its digest, vector stays"
        else "nonce moves to its digest, key to its next key"))
        (match ran with | .ok st => advanced fx st s | .error _ => false) "") ++
    -- `programs/vector/src/schemes/xmss.rs:49-55`: a kept key's counter moves to the signed
    -- leaf + 1.
    (fx.signers.filter (·.scheme == .xmss)).map fun s =>
      let got := match ran with
        | .ok st => match st.acct s.vector with
          | .vector v => some v.nextLeaf
          | _ => none
        | .error _ => none
      holds (named "model" s "nextLeaf moves to its signature's leaf + 1, which is 6")
        (got == some (xmssLeaf s.signature + 1) && got == some 6)
        s!"nextLeaf {got}, leaf {xmssLeaf s.signature}"
  | _ => [holds "model       toIx reads the advance and the passthrough" false
      "the program would reject them"]

/-- Outside the model: each signer's addresses, from its identity. -/
def addressChecks (s : Signer) : List Check :=
  let H := sha256.hash
  [ holds (named "address" s s!"vector is find_vector_pda (scheme, identity), bump {s.bump}")
      (findVectorPda H s.scheme s.identity == some (s.vector, s.bump))
      s!"model {(findVectorPda H s.scheme s.identity).map fun (a, b) => (toHex a, b)}",
    holds (named "address" s "systemPda is find_system_pda (vector)")
      ((findSystemPda H s.vector).map (·.1) == some s.systemPda) "" ]

def checks (fx : Fixture) : List Check :=
  setupChecks fx ++ fx.signers.flatMap (signerChecks fx) ++ messageChecks fx ++
    modelChecks fx ++ fx.signers.flatMap addressChecks

/-! ## Main -/

def defaultPath : String := "VectorModel/fixtures/vectors.json"

def run (path : String) : IO Bool := do
  let text ← IO.FS.readFile path
  match Json.parse text >>= Read.fixture with
  | .error e =>
    IO.println s!"FAIL  reading {path}: {e}"
    return false
  | .ok fx =>
    let cs := checks fx
    for c in cs do
      match c.failure with
      | none => IO.println s!"PASS  {c.name}"
      | some why => IO.println s!"FAIL  {c.name}{if why.isEmpty then "" else "\n        " ++ why}"
    let passed := (cs.filter (·.failure.isNone)).length
    IO.println s!"{passed}/{cs.length} checks pass against {path}"
    return passed == cs.length

def main (args : List String) : IO UInt32 := do
  let path := args.headD defaultPath
  try
    return if (← run path) then 0 else 1
  catch e =>
    IO.eprintln s!"FAIL  {path}: {e}"
    return 1

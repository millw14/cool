# Lean → Solana starter

A vesting vault for Solana, written in Lean 4, with machine-checked proofs about the code that
actually runs on-chain. It is compiled to Solana bytecode with toly's
[lean-svm](https://github.com/aeyakovenko/lean-svm) and tested in
[LiteSVM](https://github.com/LiteSVM/litesvm), an in-process Solana VM.

**For learning only. Not audited. Don't put real funds in it.**

## Run it

```bash
./scripts/build.sh
```

That script:

1. checks this repo's proofs and those of the lean-svm library it imports (`lake build`);
2. compiles `build/vesting.so` (3.3 KB, sBPF v3, zero heap);
3. prints which axioms each headline theorem relies on;
4. checks the Vector model against Blueshift's test vectors (`lake exe vector-fixtures`, 69 checks);
5. runs the `.so` in LiteSVM through 12 scenarios, including attacks.

You need `elan` (Lean) and Rust. The Lean toolchain (v4.36.0) and lean-svm download
automatically. Your other Lean projects keep their own versions. The first Rust build takes
about a minute.

To see the generated sBPF assembly:

```bash
lake exe lean-svm build Starter.Vesting Starter.Vesting.entrypoint -o build/vesting.so --dump-asm
```

## What the program does

- **Initialize** locks `total` lamports for a beneficiary. They vest linearly from slot `start`
  over `duration` slots.
- **Withdraw** lets the beneficiary take out up to what has vested so far.

The account layout and instruction format are at the top of
[`Starter/Vesting.lean`](Starter/Vesting.lean). The file reads top to bottom: the math, then
the program, then the theorems.

## What is proven

| Theorem | In plain English |
|---|---|
| `vestedImpl_eq_spec` | The 64-bit formula that runs on-chain returns exactly the math spec's number, with no overflow and no rounding drift (for durations up to 2^32 slots). |
| `vestedSpec_monotone`, `vestedSpec_le_total`, `vestedSpec_before_start`, `vestedSpec_after_end` | The schedule only goes up and never exceeds the total. Nothing has vested before the start, and everything has vested after the end. |
| `initVault_safe` | If Initialize succeeds: the vault's own key signed, the account was empty (a live schedule is never overwritten), the duration is valid, and the account holds the lamports it promises. |
| `withdraw_safe` | If Withdraw succeeds: the beneficiary signed, it's the beneficiary named in the vault, the time came from the real Clock sysvar, and the total withdrawn is at most what has vested. It has no other assumptions. |
| `withdraw_moves_exactly` | If Withdraw succeeds: the vault loses exactly `amount`, the beneficiary gains exactly `amount`, and the `withdrawn` counter goes up by exactly `amount`. |

These theorems are about `initVault` and `withdraw` themselves, the functions compiled into the
`.so`. That's the main difference from lean-svm's examples. There, the Dutch auction proves
facts about a separate `Nat` price function rather than the code that runs, and the Vault
example has no theorem about its signer checks.

## What is *not* proven

- **The compiler.** lean-svm's compiler has many proofs about individual passes plus a validator
  that checks its output. It has no single theorem saying the bytecode behaves exactly like the
  Lean code. Here, the LiteSVM test is the evidence that it does.
- **The model.** The theorems are about lean-svm's model of Solana memory (`SvmState`). They
  assume the runtime lays out accounts the way the ABI describes.
- **The entrypoint.** Parsing and opcode dispatch (`entrypoint`) aren't covered. Only the two
  handlers are.
- **`withdraw_moves_exactly` has two extra assumptions.** First, the two accounts don't overlap in
  memory and sit low enough in the address space that their fields don't wrap around, which holds
  for distinct Solana accounts. Second, it trusts the native SAT-certificate checker behind
  `bv_decide`, which its own proof and lean-svm's memory lemmas use. The other theorems use only
  Lean's standard axioms. `scripts/Axioms.lean` prints exactly what each theorem trusts.
- **Design choices, not bugs.** Vesting can't be cancelled. The creator must fund rent on top of
  `total`.

## Files

| Path | What |
|---|---|
| `Starter/Vesting.lean` | The program, the spec and every proof |
| `scripts/build.sh` | The whole pipeline: proofs, compile, axiom audit, Vector fixture check, LiteSVM test |
| `scripts/Axioms.lean` | Prints the axioms each headline theorem depends on |
| `svm-test/` | Rust LiteSVM test, pinned to the same crate versions as lean-svm's own runner |
| `lakefile.toml` | Depends on lean-svm, pinned to commit `0b534f9`. Upstream changes daily, so bump it on purpose. |

## Next steps, roughly easiest first

1. **Break it on purpose.** Delete the `isClockSysvar` check in `withdraw` and run `lake build`.
   The build fails, for two different reasons:
   - `withdraw_safe` can't be proven any more, because its clock claim has become false: a
     fake clock gets through.
   - `withdraw_moves_exactly` breaks only because its proof script walks the old sequence of
     checks. Delete the matching step and it passes again.

   Telling "the theorem is false" apart from "the proof script is stale" is the core skill.
2. **Prove the entrypoint.** Show that if `entrypoint` succeeds with opcode 1, the
   `withdraw_safe` guarantees hold for the accounts it parsed.
3. **Add a Cancel instruction** for the creator, and prove it can never take lamports that
   have already vested.
4. **Pay out SPL tokens instead of lamports**, using `LeanSVM.CPI.tokenTransferChecked`.
5. **Compare with Rust.** Write the same program with Pinocchio, then compare compute units and
   binary size.
6. **Deploy to devnet.** This needs the Agave 4.x CLI (`solana program deploy build/vesting.so`).
   Older CLIs reject sBPF v3 binaries.

---

# Vector model

A second, larger piece of this repo: a **Lean 4 model of Blueshift's
[Vector](https://github.com/blueshift-gg/vector)** program (commit `f806f6c`, MIT), with
machine-checked theorems about its authorization, replay protection and account lifecycle.
Vector lets a Solana account be controlled by a key Solana doesn't verify natively (Ed25519,
secp256k1, EIP-191, Falcon-512, ML-DSA-44, Winternitz, XMSS); Solana lists it as a candidate
replacement for durable nonces. It is **not deployed**. This was toly's public ask to "verify
phoenix / vector with lean".

Nobody had a Lean model of it. This one is checked two ways: its definitions reproduce
Blueshift's official test vectors byte for byte (`lake exe vector-fixtures`), and, in a one-off
manual check not recorded in this repository, MidTermDev's mainnet-validated Lean client
[leanclient.app](https://leanclient.app) built the same instructions-sysvar bytes our model hashes.

## Run it

```bash
lake build            # checks every proof
lake exe vector-fixtures   # 69 checks vs Blueshift's fixtures/vectors.json
lake env lean scripts/Axioms.lean   # what each headline theorem trusts
```

Files are under [`VectorModel/`](VectorModel/): `Model.lean` (the program), `Chain.lean` (the
nonce hash chain), `Theorems.lean` (handlers), `Sysvar.lean` + `Binding.lean` (the signed
message), `Bridge.lean` (links the chain to the model), `Lifecycle.lean` (account creation and
removal). 379 theorems (`scripts/Axioms.lean` prints the 83 headline ones), **0 `sorry`**, and
every one depends only on Lean's three standard axioms.

## What is proven

| Theorem (file) | In plain English |
|---|---|
| `passthrough_requires_signature` (Theorems) | If a transaction commits, every account a `Passthrough` acts for had its key sign *that transaction*, verified against the state the `Advance` actually ran in. |
| `passthrough_binds_transaction` (Binding) | A relayer can't tamper: the committed transaction matches, byte for byte apart from the signatures, one the key holder signed. |
| `runSteps_own_no_replay`, `..._nonce_never_repeats` (Bridge) | An account's nonce never repeats within its life, so a signed authorization can't land twice. Proven about the model's own `Advance`, not an abstract chain. |
| `runSteps_cancel_everything` (Bridge) | Within one life of the account, moving a vector's own nonce cancels every signature outstanding over it and its nonce accounts. (In the program as it is, re-creating the account can bring its first nonce back: see the bug below.) |
| `runSteps_na_nonce_never_repeats` (Bridge) | Nonce-account chains never repeat either. |
| `winternitz_key_changes`, `runSteps_xmss_leaves_increase` (Theorems/Bridge) | A one-time Winternitz key signs only consecutive steps; XMSS leaves only move forward while the key is kept. (Both schemes accept A→B→A, like the program — recorded as Lean `Example`s.) |
| `fixed_no_withdraw_replay`, `fixed_lives_never_share_a_nonce` (Lifecycle) | With the fix below, the next transaction in a vector's creation slot can't remove it, and a vector created by a lone `Initialize` never holds, in a later life, a nonce it held in an earlier one (Vector's documented guarantee), provided the two creation slots have different newest SlotHashes entries (true along one fork). |

SHA-256 is assumed collision-free **only on the finite set of inputs a run actually hashes**
(`NoCollisionOn`). If one of these theorems failed in practice, that run would contain a real
SHA-256 collision, or one of the theorem's other stated assumptions (such as an ideal signature
verifier, or distinct slot hashes) would be false.

## What is *not* proven

- **It's a hand-written model, not the Rust/bytecode.** Faithfulness rests on the fixture check
  and a one-off leanclient cross-check, not a mechanical extraction.
- **The hash, the signature verifiers and the per-scheme message are parameters.** Signature
  unforgeability is a stated hypothesis (`IdealVerifier` / `RunSignedOnly`), not derived; EIP-191
  and secp256k1 signatures are in fact malleable, so no theorem relies on signature uniqueness.
- **`Sysvar.promote` models the SDK's message compile, not the runtime's flag demotion** (the
  runtime makes reserved keys and invoked program ids read-only). This only affects whether a
  transaction *lands*, never the safety theorems; it is documented in `Sysvar.lean`.
- **Lifecycle's `transfer` op lets anyone send lamports to any address** (no signer gate), a
  deliberate over-approximation of the System program; the replay uses `Withdraw`, not transfer.
- Error precedence, fees, `Grow` calls, and account-list/writability requirements are not
  modelled.
- **Lives created together with an `Advance`.** `fixed_lives_never_share_a_nonce` covers only lives
  whose creating transaction leaves the account exactly as a lone `Initialize` writes it, not a
  creating transaction that also advances the new vector.

## A likely bug in Vector (for Blueshift)

Modelling the lifecycle surfaced what looks like a real defect in the **undeployed** program, since
independently reproduced in Blueshift's own Mollusk harness and proven in
[`Lifecycle.lean`](VectorModel/Lifecycle.lean):

> `Close` refuses to remove a vector in the slot it was created in (`FreshVector`), which is what
> guarantees a re-created account never reuses an old nonce. **`Withdraw` has no such check.** So a
> fixed-key vector emptied by `Withdraw` in its creation slot can be re-created at the same first
> nonce, and an already-signed `Advance` resubmitted — the authorized actions run again.

The write-up, the reproductions and the fix (add `close.rs`'s creation-slot check to
`withdraw.rs`) are in [`VectorModel/FINDING-withdraw-fresh-vector.md`](VectorModel/FINDING-withdraw-fresh-vector.md)
and [`VectorModel/repro/`](VectorModel/repro/). **This should go to Blueshift privately, and this
repository should stay private until they have fixed it. It has not been reported to them yet.**

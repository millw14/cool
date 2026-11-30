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

1. checks every proof, lean-svm's and this repo's (`lake build`);
2. compiles `build/vesting.so` (3.3 KB, sBPF v3, zero heap);
3. prints which axioms each theorem relies on;
4. runs the `.so` in LiteSVM through 12 scenarios, including attacks.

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
  memory, which holds for distinct Solana accounts. Second, it trusts the native SAT-certificate
  checker behind `bv_decide`, which lean-svm's memory lemmas use. The other theorems use only
  Lean's standard axioms. `scripts/Axioms.lean` prints exactly what each theorem trusts.
- **Design choices, not bugs.** Vesting can't be cancelled. The creator must fund rent on top of
  `total`.

## Files

| Path | What |
|---|---|
| `Starter/Vesting.lean` | The program, the spec and every proof |
| `scripts/build.sh` | The whole pipeline: proofs, compile, axiom audit, LiteSVM test |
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

#!/usr/bin/env bash
# Check every proof, compile the program to Solana bytecode, and run it in a real SVM.
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== 1/4  Check all proofs (lean-svm's and ours)"
lake build

echo "== 2/4  Compile Starter.Vesting to Solana sBPF"
mkdir -p build
lake exe lean-svm build Starter.Vesting Starter.Vesting.entrypoint -o build/vesting.so

echo "== 3/4  What the proofs trust"
lake env lean scripts/Axioms.lean

echo "== 4/4  Run build/vesting.so in LiteSVM"
cargo run --release --quiet --manifest-path svm-test/Cargo.toml

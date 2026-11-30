#!/usr/bin/env bash
# Check every proof, compile the program to Solana bytecode, check the Vector model against
# Blueshift's test vectors, and run the program in a real SVM.
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== 1/5  Check all proofs (lean-svm's and ours)"
lake build

echo "== 2/5  Compile Starter.Vesting to Solana sBPF"
mkdir -p build
lake exe lean-svm build Starter.Vesting Starter.Vesting.entrypoint -o build/vesting.so

echo "== 3/5  What the proofs trust"
lake env lean scripts/Axioms.lean

echo "== 4/5  Rebuild Blueshift's Vector test vectors with the model's definitions"
lake exe vector-fixtures

echo "== 5/5  Run build/vesting.so in LiteSVM"
cargo run --release --quiet --manifest-path svm-test/Cargo.toml

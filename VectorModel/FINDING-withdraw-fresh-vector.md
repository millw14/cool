# Finding: a `Withdraw` of every lamport skips `FreshVector`, so a vector can come back at a nonce it held

Program: Blueshift's Vector, github.com/blueshift-gg/vector at f806f6c (MIT).
Paths are in Blueshift's repository at f806f6c. Paths starting with `tests/`, `crates/` or
`.github/`, and `Readme.md`, are relative to its root; the instruction handlers (`advance.rs`,
`close.rs`, `initialize.rs`, `initialize_nonce.rs`, `passthrough.rs`, `withdraw.rs`) are in
`programs/vector/src/instructions/`; every other `.rs` path is in `programs/vector/src/`.
`repro/` means `VectorModel/repro/` in this repository.

Status: found by reading the source, modelled and proven in Lean (`VectorModel/Lifecycle.lean`),
and **reproduced in Blueshift's own Mollusk harness** against the built program:

- `repro/withdraw_fresh_vector_replay.rs` (two transactions): in one slot, the owner's `T` lands,
  mints 10,000 tokens and empties the vector; re-`Initialize` gives a first nonce `n1` equal to
  `n0`, both read from the account header; the byte-identical `T`, sent with a new fee payer,
  lands again and mints 20,000 in total.
- `repro/withdraw_one_tx_replay.rs` (one transaction, see below): the same three instructions
  land twice; 20,000 minted in total.
- `repro/withdraw_fix.patch`: the fix proposed below, the regression test
  `a_vector_empties_after_the_slot_it_was_created_in`, and the registration of the first probe.
  Against the current program the regression test fails (`Expected: Failure(Custom(8)), Got:
  Success`); with the fix it passes, and so does the rest of the suite (98 passed, 1 ignored).
  The only failures are the two probes of `withdraw_fresh_vector_replay.rs`, which assert the
  bug: both now stop at their first emptying `Withdraw` with `Custom(8)` (the `assert!`s at lines
  255 and 424 of `repro/withdraw_fresh_vector_replay.rs`; 245 and 414 in the copy that was run,
  before the header comments were added). With the fix, the one-transaction probe fails its first landing with
  `Failure(2, Custom(8))`.

The two probe files pass only while the bug is present: they are evidence, not regression
tests. Caveats on these runs:

- `vector.so` was built with locally cached platform-tools v1.54 and Agave 2.3.13's
  `cargo-build-sbf`, not with the pinned Agave v4.4.1 (`.github/workflows/ci.yml:12`).
- The harness is Mollusk 0.16 (`tests/Cargo.toml:21`) on Agave 4.3 crates (`tests/Cargo.toml:8`).
- Mollusk keeps a zero-lamport account between `process_*` calls, so the tests reset it to
  `Account::default()`, as the runtime does: Agave solana-svm 2.3.13
  `src/account_loader.rs:246-262` and solana-accounts-db 2.3.13 `src/accounts_db.rs:4636-4643`
  load a zero-lamport account as missing.

The program is undeployed (Readme.md:131).

## Summary

`Close` refuses to remove a vector in the slot it was created in (close.rs:71-73,
`FreshVector`). The code and the Readme give the reason: an account closed and created again in
that slot "would start from a nonce it held before" (close.rs:71-72; also error.rs:34-37,
state.rs:36-38, Readme.md:333). `Withdraw` has no such check. It empties an Ed25519, EIP-191,
secp256k1, Falcon-512 or ML-DSA-44 vector in any slot (withdraw.rs:70-88; only Winternitz and
XMSS are refused, withdraw.rs:76-78), and the runtime then removes the account (close.rs:13-14,
Readme.md:336). `Initialize` is open to anyone and funds only the shortfall (initialize.rs:23-24,
126-144). The first nonce is SHA256(seed ‖ latest slot-hash entry) (initialize.rs:93, 166), and
that entry stays the same for the whole slot (state.rs:130-131). So anyone can create the vector
again in the same slot, at exactly the same first nonce. An owner's transaction that advanced the
vector over that nonce and emptied it can then be sent again, unchanged, with another fee payer.
The program accepts the same signature over the same digest, and the transaction runs again in
full. This can repeat until the slot ends. If the owner's transaction itself creates the vector
(`[Initialize, Advance, Passthrough(…, Withdraw everything)]`), resubmitting it unchanged
re-creates the vector at the same first nonce and lands again, with no separate re-creation; then
only a holder of the `Initialize` payer's key can replay it.

The preconditions are narrow: the owner's own transaction has to empty the vector in its
creation slot, signing over the vector's own nonce. The fix is one check in `Withdraw`,
mirroring close.rs:73.

## Affected code

| Where | What it does |
|---|---|
| withdraw.rs:45-62 | `try_from`: checks the signer (45-47), loads the vector (51), parses the amount (53-56), records `rotates` (62). It never reads the clock or `header.created()`. |
| withdraw.rs:70-88 | `process`: `checked_sub` (71-75); refuses `remaining == 0` only `if self.rotates` (76-78, `KeyRotates`); moves the lamports (79-85). |
| withdraw.rs:7-10 | Its doc treats emptying as closing: a rotating account "refuses nothing: it would close, which `Close` refuses it". That reasoning is applied to `KeyRotates` only, not to `FreshVector`. |
| close.rs:71-73 | `None if header.created() >= slot => return Err(VectorError::FreshVector.into())`, with the comment "An account closed and created again in the slot it was created in would start from a nonce it held before." |
| close.rs:13-14, Readme.md:336 | "The runtime removes an account with no lamports at the end of the transaction." |
| initialize.rs:23-24 | "Anyone can, for any key". |
| initialize.rs:26-29 | The first nonce is new only "in a later slot". |
| initialize.rs:80-85, 126-144 | An address the program does not own is created; one that already holds lamports is funded only up to rent exemption (also pinocchio-system 0.6.1 `src/lib.rs:158-188`; Readme.md:328-329). |
| initialize.rs:93, 166-168 | `seed = SHA256(key)`; `nonce = SHA256(seed ‖ latest_slot_hash())`; `created = slot`. |
| state.rs:130-140 | `latest_slot_hash`: the newest SlotHashes entry, 40 bytes, "the same for every instruction in a slot and different in the next". |
| state.rs:36-38, error.rs:34-37, Readme.md:214, Readme.md:333 | State the guarantee, and name `Close` as the only place it is enforced. |
| Readme.md:129, 218-220, 422 | "The Vector nonce prevents replay of successful transactions"; a relayer's role "is limited to transport and fee payment"; moving the own nonce cancels every outstanding signature. The replay contradicts all three within the slot. |
| advance.rs:110-134, passthrough.rs:142-176 | Neither checks a vector's creation slot. Only nonce accounts are refused in their creation slot (state.rs:212-214). So nothing stops a vector from being advanced, and emptied, in the slot it was created in. |
| tests/hardening.rs:177-192 | Tests the creation-slot refusal for `Close` only. |
| tests/rotation.rs:477-489 | Tests `Withdraw` of every lamport for rotating keys (`KeyRotates`). No test covers it for fixed keys in the creation slot. |

Outside Vector: the runtime loads an account with zero lamports as missing. See Agave solana-svm
2.3.13 `src/account_loader.rs:246-262` (within a batch: "a previous transaction deallocated this
account … so it can be created fresh") and solana-accounts-db 2.3.13 `src/accounts_db.rs:4636-4643`
("returns None for accounts with zero lamports"). These are the versions in the local cargo
cache; the Readme asks for Agave 4.2.2 or later (Readme.md:27), whose sources were not checked.

## Attack sequence

Take a vector `V` with a fixed-key scheme (Ed25519, EIP-191, secp256k1, Falcon-512 or ML-DSA-44),
address `A = PDA("vector", [scheme], SHA256(K))`, key `K`. Every step happens in one slot `s`.

1. **Creation.** Someone (anyone) lands `Initialize(scheme, K)`. `V` gets
   `nonce = n₀ = SHA256(SHA256(K) ‖ entry(s))` and `created = s`, where `entry(s)` is the newest
   SlotHashes entry during slot `s` (initialize.rs:93, 166-168).
2. **The owner's transaction `T`**, in slot `s`: `[Advance(valid_until ≥ s; V over its own nonce
   n₀), Passthrough(V: …any actions…, Withdraw(V → R, every lamport L))]`. The `Advance` verifies
   the owner's signature over `"vector:" ‖ d`, with `d = SHA256(m ‖ n₀ ‖ A ‖ next_key)`, and sets
   `V.nonce = d`. The `Withdraw` takes `V` to 0 lamports. `Close` would fail here with
   `FreshVector`; `Withdraw` does not. At the end of `T`, the runtime removes `V`.
3. **Re-creation**, a separate transaction in slot `s`, sent by anyone: send `L` lamports to `A`,
   then `Initialize(scheme, K)`. `A` is no longer the program's, so `Initialize` creates it
   again and funds nothing more if `L` covers rent (initialize.rs:126-144). The seed and the
   slot-hash entry are the same, so `V.nonce = n₀` and `created = s` again: the account is
   byte for byte the one step 1 wrote.
4. **Replay**, in slot `s`: resubmit `T`'s instructions unchanged, with any fee payer. If `T`'s fee
   payer appears in none of its instructions, the instructions sysvar is the same, so `Advance`
   computes the same message `m` (advance.rs:146-166) and the same digest `d`. The signature
   verifies again, `V.nonce` becomes `d` again, and the `Passthrough` runs every action of `T`
   again, the `Withdraw` included. Readme.md:146 already notes that signed bytes can be sent
   "with their own fee payer". `V` is removed again.
5. Steps 3 and 4 repeat as long as slot `s` lasts.

For a `T` without an `Initialize`, steps 3 and 4 need two transactions. Inside `T`'s own
transaction the emptied account still exists and is still the program's: an `Initialize` carrying
the key there fails with `AccountAlreadyInitialized` (initialize.rs:80-83), and one with empty data
takes the grow path, which refuses a complete account (initialize.rs:184-186). And adding an
`Initialize` to the replayed transaction would change its message.

**The one-transaction variant.** If `T` is `[Initialize(payer P), Advance(V over n₀),
Passthrough(V: …, Withdraw everything)]`, its own `Initialize` creates `V` at `n₀`, so steps 3 and
4 collapse into resubmitting `T` unchanged in slot `s`: it re-creates `V` itself, at the same first
nonce, and lands again. The owner must know `n₀` when signing, which is possible once the parent
bank of slot `s` is frozen (the newest SlotHashes entry during slot `s` is the parent's). `P` is
listed as a signer inside the `Initialize` (`AccountMeta::new(*payer, true)`,
crates/core/src/instructions.rs:40), so its signer flag is in the signed message: on a cluster only
a holder of `P`'s key can replay, typically a sponsoring relayer or fee payer. Checked in the
Mollusk harness (`repro/withdraw_one_tx_replay.rs`) and in Lean
(`Example.oneTx_replay_pays_twice`, `Example.oneTx_fixed_pays_nothing`). The fix refuses it too:
the first landing already fails with `FreshVector`.

## Preconditions

- The vector's scheme keeps its key. Winternitz and XMSS vectors cannot be emptied
  (withdraw.rs:76-78, close.rs:74-77).
- The owner's transaction lands in the vector's creation slot, signs over the vector's own
  nonce, and leaves the vector with no lamports. In that slot only a `Withdraw` can do the last
  part, since `Close` refuses (`withdraw_replay` below proves that). A plausible way in: an
  integration that creates a vector, acts with it and reclaims its rent in one slot or one
  bundle, written to use `Withdraw` of every lamport because `Close` returns `FreshVector`
  there.
- Every other signer of that `Advance` must also be at its old nonce again. In practice the
  `Advance` has this vector as its only signer. An entry over a nonce account does not come
  back either, because the nonce account's own nonce has moved.
- The replay is a new Solana transaction with the same instructions. The instructions sysvar
  carries each account's message-level signer and writable flags (Readme.md:413), so every
  account that signs `T` at transaction level and appears in any of its instructions (the fee
  payer, an `Initialize` payer, a keypair token authority) must sign the replay too: only holders
  of those keys can replay. A fee payer that no instruction lists leaves the bytes unchanged
  (`Sysvar.preimage_feePayer_unlisted`, `Sysvar.advanceMessage_feePayer_unlisted`), so a new fee
  payer is free. The writable flags must match, which the replayer can arrange, since it builds
  the message header. Every instruction of `T` must succeed again, for example token balances
  must still cover its transfers.
- Someone creates the vector again in the same slot (anyone can) and funds it enough for `T`'s
  `Withdraw` to succeed again.
- Everything happens within one slot (about 400 ms), so the replayer must see `T` and act within
  that slot. The leader, a relayer or bundle submitter that holds `T`, or a fast observer can,
  given the signatures above (for the one-transaction variant, `P`'s).

## Impact (stated conservatively)

- **What runs again:** exactly `T`: the same instructions, accounts and data, once per
  replay. `T`'s actions run against the vector's other assets, which survive its removal: token
  accounts it has authority over, its system PDA (`[vector address, system_bump]`, the same in
  every life of the address, passthrough.rs:236-242), and any authority it holds in other
  programs. Any other transaction the owner signed over `n₀` and that `T` overtook also becomes
  valid again for the rest of the slot. That includes authorizations over the vector's nonce
  accounts made with `signedNonce(N, n₀)`: `T` cancelled them when it moved the vector's own
  nonce ("Cancel everything", Readme.md:422; advance.rs:124-129; state.rs:218-221), and
  re-creation restores `n₀`, so within the slot they are valid again, provided the nonce account
  survives from an earlier life of the address (one created in slot `s` is refused,
  `FreshNonce`, state.rs:212-214).
- **Who receives funds:** only the recipients `T` names. The signature covers every
  destination and amount (Readme.md:340). `T`'s `Withdraw` receiver gets the re-created vector's
  lamports again, and those lamports are the replayer's.
- **What an attacker can gain:** a recipient of `T` (a merchant paid from a token account the
  vector controls, a counterparty of a trade) is paid again on every replay, at the owner's
  expense, until the slot ends or the owner's balances run out. If that recipient is also
  `T`'s `Withdraw` receiver, the lamports it puts into the vector come straight back to it.
- **What an attacker cannot do:** change any instruction, account, amount or recipient; sign
  anything new; act after slot `s`, because a vector created in a later slot starts from a
  different entry and the old signature no longer verifies; replay a Winternitz or XMSS vector;
  replay what was signed over a nonce account whose nonce has moved, or an `Advance` whose other
  signers have moved on.
- **Who pays:** the replayer funds each re-creation (`L` lamports, which go to `T`'s `Withdraw`
  receiver, plus any rent shortfall) and the fees. The owner pays for everything else `T` moves
  out of accounts the vector controls.
- **Deployment:** none. The program is undeployed (Readme.md:131), so nothing is at risk today.

## Suggested fix

In `Withdraw`, refuse to empty a vector in the slot it was created in, as `Close` does
(close.rs:73). One check, plus the slot read:

```rust
// withdraw.rs
use pinocchio::sysvars::{clock::Clock, Sysvar};

pub struct Withdraw<'a> {
    // ...
    rotates: bool,
    /// The slot the account was created in.
    created: u64,
}

// in try_from:
let (scheme, header) = VectorAccount::load(vector)?;
// ...
Ok(Self { vector, receiver, lamports, rotates: scheme.next_key_len != 0, created: header.created() })

// in process, after the KeyRotates check:
// Emptied, the account is removed; created again in the slot it was created
// in, it would start from a nonce it held before (as close.rs:71-73).
if remaining == 0 && self.created >= Clock::get()?.slot {
    return Err(VectorError::FreshVector.into());
}
```

Also update the documentation of `FreshVector` to say "`Close`, or `Withdraw` of every
lamport": error.rs:34-37, the error table at Readme.md:214, and Readme.md:333 and 336.
Readme.md:127 already says this for `KeyRotates`.

Regression test, a `Withdraw` twin of `a_vector_closes_after_the_slot_it_was_created_in`
(tests/hardening.rs:177-192), in the same file and harness (`create_withdraw_subinstruction`
must be imported). It was run (`repro/withdraw_fix.patch`): it fails against the program as it is
and passes with the fix, and the rest of the suite is unchanged:

```rust
#[test]
fn a_vector_empties_after_the_slot_it_was_created_in() {
    let world = World::new();
    let lamports = world.accounts[0].1.lamports;
    let withdraw = create_passthrough_instruction(
        &ED25519,
        &world.identity,
        &[create_withdraw_subinstruction(&ED25519, &world.identity, &world.receiver, lamports)],
    );
    let transaction = world.advance(u64::MAX, &[withdraw], |d| world.signs(d));
    let transaction: Vec<_> = transaction.iter().collect();

    // Created in slot 0.
    process_transaction(
        &at(0),
        &transaction,
        &world.accounts,
        &[Check::err(VectorError::FreshVector.into())],
    );
    process_transaction(&at(1), &transaction, &world.accounts, &[Check::success()]);
}
```

An end-to-end test of the replay itself, in one slot, is `repro/withdraw_fresh_vector_replay.rs`;
inverted to expect `FreshVector` on step 2, it would guard the fix too:

1. `Initialize`;
2. `[Advance, Passthrough(transfer, Withdraw everything)]`;
3. fund the address and `Initialize` again;
4. the same instructions again (`process_transaction` already uses a fresh fee payer each time,
   tests/common.rs:55-73).

Without the fix the last step should succeed; with it, step 2 fails with `FreshVector`. If the
harness keeps zero-lamport accounts, reset the vector's account between steps 2 and 3, as the
runtime does.

## Lean evidence

File: `VectorModel/Lifecycle.lean` (imports `VectorModel.Model`, `Chain` for `naGenesis` and
`chains_disjoint`, `Theorems` for `advance_signed_by_current_key`, and `Bridge` for the chain
lemmas behind `fixed_lives_never_share_a_nonce`). It reuses `Model.lean`'s `State`, `Acct`,
`VectorAcct`, `NonceAcct`, `Entry` and `advance`/`advanceEntry` unchanged, and adds:

- lamports;
- a slot-hash entry per slot (`Env.entry`, 40 bytes);
- `Initialize`, `InitializeNonce`, `Withdraw`, `Close` and the System `Transfer`, at top level
  or inside a `Passthrough`, each with its Rust checks cited;
- removal of zero-lamport accounts at the end of a transaction;
- runs of transactions.

`fix = false` is the program at f806f6c; `fix = true` adds the check proposed above.
`VectorModel.lean` imports the file, so `lake build` checks it; `lake env lean
VectorModel/Lifecycle.lean` checks it alone. There is no `sorry` and no `native_decide`, and
`#print axioms` on the theorems below lists only `propext`, `Classical.choice` and
`Quot.sound`.

The defect (program as it is):

- `withdraw_replay`: within one slot, suppose a run has transaction `p` = `Initialize`, `p+1` =
  the owner's `T` (its first `Advance` lists `e`, over the vector's own nonce), the vector gone
  after `T`, and a later `Initialize` with the same key (transaction `q`, `p + 1 < q`). Then:
  - `T` contains a `Withdraw` from the vector;
  - the key is fixed;
  - the re-created account is identical to the first, first nonce
    `SHA256(SHA256(key) ‖ entry s)` included;
  - the verifier accepted `e.sig` over `"vector:" ‖ d` in `T`;
  - `advanceEntry` accepts the very same entry `e` again and sets the nonce to `d`.

  The verifier assumption is the model's usual one: `verify` is a function. Nothing is assumed
  about the hash.
- `withdraw_replay_advance`: for a one-signer `Advance`, the whole `Advance` instruction
  succeeds again.
- `withdraw_replay_tx`: for `T = [Advance [e], Passthrough [V] [Withdraw V → r, L]]`, once the
  re-created vector holds `L` lamports, the same `T` commits again, removes the vector again and
  pays `r` again.
- `close_freshVector`, `withdraw_all_fresh`, `fixed_withdraw_all_freshVector`: the asymmetry at
  the level of single instructions.
- `Example.replay_pays_twice`, `Example.created_twice_in_one_slot`: a concrete run (stand-in
  hash and verifier, checked by `decide +kernel`) in which the receiver is paid twice and the
  vector is created twice in slot 5.
- `Example.fixed_pays_nothing`, `Example.fixed_refuses`: with the fix, the same run pays
  nothing; `T` fails with `FreshVector` and the second `Initialize` fails.
- `Example.withdraw_replay_applies`, `Example.withdraw_replay_tx_applies`: the general theorems
  instantiated on that run, so their hypotheses can all hold.
- `Example.oneTx_replay_pays_twice`, `Example.oneTx_fixed_pays_nothing`: the one-transaction
  variant pays twice, and with the fix nothing.
- `withdraw_requires_signature`, `close_requires_signature`: a committed `Withdraw` or `Close` of
  a vector ran only after its transaction's first `Advance` verified a signature under the key
  the vector held in the world that `Advance` ran in. This is the Lean counterpart of "the
  signature covers every destination and amount": the replayed `Withdraw` is the owner's.

The fix (`fix = true`):

- `fixed_removed_later_slot`: once transaction `p` creates a vector at an address, any later
  transaction `q` that finds the address without a vector runs in a later slot than `p`.
- `fixed_recreation_later_slot`: any two transactions `p < q` that create a vector at the same
  address run in slots `slot p < slot q`, and each vector records its slot.
- `fixed_creation_inputs_differ`: their creation inputs `seed ‖ entry(created)` differ, whatever
  the seeds, given that the two creation slots have different newest SlotHashes entries. That
  holds along one fork: during slot `s` the newest entry is `(parent slot, parent hash)` (Agave
  solana-runtime 2.3.13 bank.rs:1440-1446 updates SlotHashes before the slot's transactions,
  bank.rs:2283-2295 adds the parent's), and distinct slots on one fork have distinct parents.
- `fixed_first_nonces_differ`: for lives created by `Initialize` alone, the actual creation inputs
  `SHA256(key) ‖ entry(slot)` differ, and with no SHA-256 collision between those two inputs, so
  do the first nonces.
- `fixed_no_withdraw_replay`: after a lone `Initialize` in slot `s`, no transaction of slot `s`
  leaves the address without an account of the program: the attack's step 2 cannot happen.
- `fixed_lives_never_share_a_nonce`: the guarantee the fix restores. For lives created by
  `Initialize` alone, a life follows the hash chain from its creation input along its committed
  transactions' signer steps (`execTxL_own_nonce`, `stateAt_own_nonce`), so, with no SHA-256
  collision among the two lives' chain inputs, no nonce of one life is a nonce of the other.
  `Example.fixed_lives_never_share_a_nonce_applies` instantiates it with every hypothesis met.
  Not covered: a creating transaction that also advances the new vector, and a lemma that the
  `NoCollisionOn` set holds exactly the bytes the entries hashed (it is the chains' inputs).
- The slot-hash assumption of these theorems is about the two creation slots only. Stated for
  all slots it could not hold: the entry is 40 bytes, so it cannot be injective on every slot,
  and theorems assuming it would be vacuous.

Nonce accounts, already correct in the program as it is:

- `nonce_removed_later_slot`, `nonce_recreation_later_slot`, `nonce_creation_inputs_differ`,
  `nonce_first_nonces_differ`: the same facts. `Close` is the only way to remove a nonce account,
  and it checks `FreshNonce` (close.rs:67-69, state.rs:212-214).

`KeyRotates`:

- `rotating_vector_never_removed`: a Winternitz or XMSS vector, once present, is present with
  the same scheme in every later state.
- `initializeNonce_keyRotates`, `close_keyRotates`, `withdraw_all_keyRotates`: the three refusals.
- `rotating_vector_has_no_nonce_account`: in a run from no program accounts, no nonce account
  ever names a rotating vector. This assumes the address derivation never gives one address to
  a fixed-key and a rotating (scheme, seed) pair among the pairs that run's `Initialize`
  instructions name, which is collision resistance on those inputs only.

What the Lean model leaves out:

- the message is a parameter, as in `Model.lean`. The replay theorems take the replayed
  transaction's message to be `T`'s. On chain it is when the instructions are the same and
  neither fee payer is in any of them: `Sysvar.advanceMessage_feePayer_unlisted` proves the bytes
  and the message are then the same, but `Lifecycle.lean` does not import `Sysvar.lean`, so the
  replay theorems state the equality as their own hypothesis (`T`'s message is one value);
- the SlotHashes sysvar's contents, fees, `Initialize`'s payer and key validation, the runtime's
  rent-state check, ML-DSA-44's grow calls, a `Passthrough` signer acting as its system PDA,
  u64 overflow, account writability;
- instructions of other programs, apart from the System `Transfer`, which change nothing here.
  A program a `Passthrough` calls cannot call Vector's `Withdraw` or `Close` back with the
  vector's signer privilege: the runtime refuses A → B → A reentrancy (solana-program-runtime
  4.3.2 src/invoke_context.rs:295-297, 2.3.13 :280-281);
- a `Withdraw` to its own vector of 0 lamports, which the program lets through as a no-op and the
  model refuses (`runOp_withdraw_ok`).

The invariants (the fix, nonce accounts, `KeyRotates`) are about what the modelled instructions
can do to the program's accounts. On chain, other programs can also add lamports to an account
of the program; in the model only the System `Transfer` does that. Added lamports never create or
remove an account, so they do not affect these statements. This argument is not formalized. The
replay theorems assume that the transactions committed.

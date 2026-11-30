-- Lists the axioms each headline theorem depends on. Run: lake env lean scripts/Axioms.lean
-- propext, Classical.choice and Quot.sound are Lean's standard axioms. Names containing
-- `bv_decide` mean the proof also trusts the native SAT-certificate checker behind bv_decide.
import Starter
import VectorModel
open Starter.Vesting
#print axioms vestedImpl_eq_spec
#print axioms vestedSpec_monotone
#print axioms vestedSpec_le_total
#print axioms vestedSpec_before_start
#print axioms vestedSpec_after_end
#print axioms initVault_safe
#print axioms withdraw_safe
#print axioms withdraw_moves_exactly

/-! ## Blueshift's Vector (VectorModel) -/

open VectorModel

-- Authorization: a Passthrough, a Withdraw or a Close acts only for a key that verified.
#print axioms advance_signed_by_current_key
#print axioms passthrough_requires_signature
#print axioms Lifecycle.passthroughL_requires_signature
#print axioms Lifecycle.withdraw_requires_signature
#print axioms Lifecycle.close_requires_signature

-- Message binding: the bytes, the message, and what a verified signature binds.
#print axioms signedPrefix_eq
#print axioms Sysvar.preimage_eq
#print axioms Sysvar.preimage_eq_iff
#print axioms Sysvar.preimageRead_eq_iff
#print axioms Sysvar.advanceMessage_eq_iff
#print axioms Sysvar.advanceMessage_fixes_others
#print axioms Sysvar.digestOf_fixes_transaction
#print axioms Sysvar.advanceMessage_feePayer_unlisted
#print axioms Binding.passthrough_requires_signature_raw
#print axioms Binding.signed_digest_fixes_transaction
#print axioms Binding.passthrough_binds_transaction

-- Projection of runs onto the hash chains, and no replay within one life.
#print axioms nonce_never_repeats
#print axioms no_replay
#print axioms na_no_replay
#print axioms runSteps_own_nonce_at
#print axioms runSteps_own_step
#print axioms runSteps_own_nonce_never_repeats
#print axioms runSteps_own_no_replay
#print axioms runAdvances_own_nonce_never_repeats
#print axioms runTxs_own_nonce
#print axioms mem_ownInputs

-- Nonce accounts.
#print axioms runSteps_na_nonce_at
#print axioms runSteps_na_step
#print axioms runSteps_na_nonce_never_repeats
#print axioms runSteps_na_no_replay
#print axioms mem_naInputs
#print axioms na_no_cross_account_replay

-- Revocation and ordered pre-signing.
#print axioms signed_over_nonce_lands_only_there
#print axioms na_signed_over_nonce_lands_only_there
#print axioms presigned_lands_after_first
#print axioms runSteps_presigned_after_first
#print axioms runSteps_cancelled

-- Cancel everything.
#print axioms cancel_everything
#print axioms cancel_everything_nonce_accounts
#print axioms runSteps_cancel_everything

-- What a key holder signed, under the per-run no-forgery hypothesis.
#print axioms signed_injective
#print axioms not_idealVerifier_of_complete
#print axioms RunSignedOnly.of_idealVerifier
#print axioms signed_input_mem
#print axioms signed_input_mem_multi
#print axioms own_step_signed_auth
#print axioms nonce_step_signed_pins
#print axioms runSteps_own_accepts_auth
#print axioms runSteps_na_accepts_auth
#print axioms runSteps_accepts_current_auth

-- Two lives; and one-time keys: a Winternitz key changes, XMSS leaves move forward.
#print axioms chains_disjoint
#print axioms na_chains_disjoint
#print axioms runSteps_lives_disjoint
#print axioms runSteps_na_lives_disjoint
#print axioms winternitz_key_changes
#print axioms runSteps_xmss_leaves_increase

-- The lifecycle: the replay in the program as it is, and the fix.
#print axioms Lifecycle.withdraw_replay
#print axioms Lifecycle.withdraw_replay_advance
#print axioms Lifecycle.withdraw_replay_tx
#print axioms Lifecycle.Example.replay_pays_twice
#print axioms Lifecycle.Example.oneTx_replay_pays_twice
#print axioms Lifecycle.Example.fixed_pays_nothing
#print axioms Lifecycle.Example.oneTx_fixed_pays_nothing
#print axioms Lifecycle.Example.fixed_refuses
#print axioms Lifecycle.Example.withdraw_replay_applies
#print axioms Lifecycle.Example.withdraw_replay_tx_applies
#print axioms Lifecycle.fixed_removed_later_slot
#print axioms Lifecycle.fixed_recreation_later_slot
#print axioms Lifecycle.fixed_creation_inputs_differ
#print axioms Lifecycle.fixed_first_nonces_differ
#print axioms Lifecycle.fixed_no_withdraw_replay
#print axioms Lifecycle.nonce_recreation_later_slot
#print axioms Lifecycle.nonce_creation_inputs_differ
#print axioms Lifecycle.nonce_first_nonces_differ
#print axioms Lifecycle.rotating_vector_never_removed
#print axioms Lifecycle.rotating_vector_has_no_nonce_account
#print axioms Lifecycle.execTxL_own_nonce
#print axioms Lifecycle.stateAt_own_nonce
#print axioms Lifecycle.fixed_lives_never_share_a_nonce
#print axioms Lifecycle.Example.fixed_first_nonces_differ_applies
#print axioms Lifecycle.Example.fixed_lives_never_share_a_nonce_applies
#print axioms Lifecycle.Example.fixed_no_withdraw_replay_applies
#print axioms Lifecycle.Example.withdraw_requires_signature_applies

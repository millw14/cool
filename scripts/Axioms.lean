-- Lists the axioms each headline theorem depends on. Run: lake env lean scripts/Axioms.lean
-- propext, Classical.choice and Quot.sound are Lean's standard axioms. Names containing
-- `bv_decide` mean the proof also trusts the native SAT-certificate checker behind bv_decide.
import Starter
open Starter.Vesting
#print axioms vestedImpl_eq_spec
#print axioms vestedSpec_monotone
#print axioms initVault_safe
#print axioms withdraw_safe
#print axioms withdraw_moves_exactly

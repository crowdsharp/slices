import PaleyZygmundAnticoncDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

namespace PaleyZygmundAnticoncDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  classical
  intro split cauchy square n p Z θ hp hmass hθ hθ' h2 μ
  let A := Finset.univ.filter (fun i : Fin n => θ * μ < Z i)
  have nonneg : 0 ≤ μ := sum_nonneg fun i _ => mul_nonneg (hp i).1 (hp i).2
  rw [← mul_pow]
  exact square _ _ _ _ (mul_nonneg (sub_nonneg.mpr hθ') nonneg)
    (split n p Z θ hp hmass hθ hθ') (cauchy n p Z A fun i => (hp i).1) h2

#print axioms reduction_gate_ok
end PaleyZygmundAnticoncDag.ReductionGate

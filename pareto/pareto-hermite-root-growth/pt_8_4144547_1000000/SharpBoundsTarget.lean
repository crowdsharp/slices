import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-hermite-root-growth`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Hermite Orthogonal Polynomial Max Root: Degree n vs. r_max(He_n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 1 ≤ y ∧ ∃ (n : ℕ) (r : ℝ), 2 ≤ n ∧ x ≤ (n : ℝ) ∧ y ≤ r ∧ deriv^[n] (fun u : ℝ => Real.exp (-u ^ 2 / 2)) r = 0

theorem target_point : pareto_pred (8) (4.144547) := by
  let f (x : ℝ) := Polynomial.aeval x (Polynomial.hermite 8)
  have hcont : Continuous f := Polynomial.continuous_aeval _
  have h1 : f 4.144547 < 0 := by
    norm_num [f,Polynomial.hermite,Polynomial.derivative_sub,Polynomial.derivative_mul,Polynomial.aeval_natCast,map_ofNat]
  have h2 : 0 < f 4.145 := by
    norm_num [f,Polynomial.hermite,Polynomial.derivative_sub,Polynomial.derivative_mul,Polynomial.aeval_natCast,map_ofNat]
  obtain ⟨r,hr,hzero⟩ := intermediate_value_Icc (show (4.144547:ℝ) ≤ 4.145 by norm_num)
    hcont.continuousOn ⟨h1.le,h2.le⟩
  refine ⟨by norm_num,by norm_num,8,r,by decide,by norm_num,hr.1,?_⟩
  simp only [neg_div]
  rw [Polynomial.deriv_gaussian_eq_hermite_mul_gaussian,show Polynomial.aeval r (Polynomial.hermite 8) = 0 from hzero,mul_zero,zero_mul]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point

import GaussLegendreQuadDag.Specs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Algebra.Polynomial

open scoped Classical

namespace GaussLegendreQuadDag.GaussQuadratureDoubleDegreeExactnessWitness


theorem gauss_quad_2n1_exact_ok : GaussLegendreQuadDag.Specs.GaussQuadratureDoubleDegreeExactnessWitnessSpec := by
  intro n hn P x w hm hd hx horth hlow f hf
  let q := f /ₘ P
  let r := f %ₘ P
  have hP1 : P ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at hd
    omega
  have hq : q.natDegree < n := by
    dsimp [q]
    rw [Polynomial.natDegree_divByMonic f hm, hd]
    omega
  have hr : r.natDegree < n := by
    rw [← hd]
    exact Polynomial.natDegree_modByMonic_lt f hm hP1
  have hdecomp : f = q * P + r := by
    simpa only [q, r, add_comm, mul_comm] using (Polynomial.modByMonic_add_div f P).symm
  have hvalues (i : Fin n) : f.eval (x i) = r.eval (x i) := by
    rw [hdecomp, Polynomial.eval_add, Polynomial.eval_mul, hx i, mul_zero, zero_add]
  calc
    _ = ∫ t in (-1 : ℝ)..1, (q * P + r).eval t := by rw [← hdecomp]
    _ = (∫ t in (-1 : ℝ)..1, (q * P).eval t) + ∫ t in (-1 : ℝ)..1, r.eval t := by
      simp only [Polynomial.eval_add]
      exact intervalIntegral.integral_add ((q * P).continuous.intervalIntegrable (-1) 1)
        (r.continuous.intervalIntegrable (-1) 1)
    _ = _ := by rw [horth q hq, zero_add, hlow r hr]; simp only [hvalues]

end GaussLegendreQuadDag.GaussQuadratureDoubleDegreeExactnessWitness

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Schoenberg Zero-Sum Squared Euclidean Distance Negative-Type Identity (`lemma-schoenberg-squared-distance-negative-type`): When ∑ c_i = 0, both ∑_{i,j} c_i c_j ‖x_i‖² and ∑_{i,j} c_i c_j ‖x_j‖² vanish, leaving −2 ∑_{i,j} c_i c_j ⟨x_i, x_j⟩ = −2 ‖∑ c_i x_i‖₂². -/
def lemma_schoenberg_squared_distance_negative_type_spec : Prop :=
  ∀ (d m : ℕ) (pts : Fin m → Fin d → ℝ) (c : Fin m → ℝ),
    (∑ i : Fin m, c i = 0) →
    (∑ i : Fin m, ∑ j : Fin m, c i * c j * (∑ k : Fin d, (pts i k - pts j k) ^ 2)) =
      -2 * (∑ k : Fin d, (∑ i : Fin m, c i * pts i k) ^ 2)

private theorem rotateSum {m d : ℕ} (f : Fin m → Fin m → Fin d → ℝ) :
    (∑ i,∑ j,∑ k,f i j k) = ∑ k,∑ i,∑ j,f i j k := by
  calc
    _ = ∑ i,∑ k,∑ j,f i j k := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

theorem target_lemma : lemma_schoenberg_squared_distance_negative_type_spec := by
  intro d m pts c hc
  have coord (u : Fin m → ℝ) : (∑ i,∑ j,c i*c j*(u i-u j)^2) = -2*(∑ i,c i*u i)^2 := by
    have e (i j) : c i*c j*(u i-u j)^2 = (c i*u i^2)*c j + c i*(c j*u j^2) - (2*(c i*u i))*(c j*u j) := by ring
    simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,hc]
    ring
  simp_rw [Finset.mul_sum]
  rw [rotateSum]
  simp_rw [fun k => coord (fun i => pts i k)]


end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

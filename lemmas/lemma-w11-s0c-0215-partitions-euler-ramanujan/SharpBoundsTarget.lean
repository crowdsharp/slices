import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0215-partitions-euler-ramanujan`) feeding `summit-partitions-euler-ramanujan` (Euler's Partition & Pentagonal Theorems, Ramanujan Congruences & HR Bounds):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 44, Offset 6) -/
def w11_s0c_0215_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((44 : ℝ) * M i j + (6 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((44 : ℝ) * M i j + (6 : ℝ)) ^ 2)

theorem target_lemma : w11_s0c_0215_spec := by
  intro r c M
  let f (i : Fin r) (j : Fin c) := (44 : ℝ) * M i j + 6
  have sqSum {n : ℕ} (g : Fin n → ℝ) :
      (∑ i, g i)^2 ≤ (n : ℝ) * ∑ i, (g i)^2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g (fun _ : Fin n => (1 : ℝ))
    simpa [mul_comm] using h
  change (∑ i, ∑ j, f i j)^2 ≤ (r : ℝ) * c * (∑ i, ∑ j, (f i j)^2)
  calc
    _ ≤ (r : ℝ) * ∑ i, (∑ j, f i j)^2 := sqSum _
    _ ≤ (r : ℝ) * ∑ i, (c : ℝ) * (∑ j, (f i j)^2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => sqSum (f i)) (Nat.cast_nonneg r)
    _ = _ := by rw [← Finset.mul_sum]; ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

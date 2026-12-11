import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0213-catalan-motzkin-bell`) feeding `summit-catalan-motzkin-bell` (Catalan, Motzkin, Bell, Narayana & Schröder Enumeration):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 42, Offset 6) -/
def w11_s0c_0213_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((42 : ℝ) * M i j + (6 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((42 : ℝ) * M i j + (6 : ℝ)) ^ 2)

theorem target_lemma : w11_s0c_0213_spec := by
  intro r c M
  let f (i : Fin r) (j : Fin c) : ℝ := 42*M i j+6
  have hR (i : Fin r) : (∑ j : Fin c, f i j)^2 ≤ (c:ℝ)*(∑ j : Fin c, (f i j)^2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin c => (1:ℝ)) (f i)
  change (∑ i : Fin r, ∑ j : Fin c, f i j)^2 ≤
    (r:ℝ)*(c:ℝ)*(∑ i : Fin r, ∑ j : Fin c, (f i j)^2)
  calc
    _ ≤ (r:ℝ)*(∑ i : Fin r, (∑ j : Fin c, f i j)^2) := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin r => (1:ℝ)) (fun i => ∑ j : Fin c, f i j)
    _ ≤ (r:ℝ)*(∑ i : Fin r, (c:ℝ)*(∑ j : Fin c, (f i j)^2)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hR i) (Nat.cast_nonneg r)
    _ = _ := by rw [← Finset.mul_sum,mul_assoc]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

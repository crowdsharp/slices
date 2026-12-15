import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-104-2-littlewood-offord-erdos-halasz-a`) feeding `summit-w11-littlewood-offord-erdos-halasz-anticoncentration-frontier` (Inverse Littlewood–Offord & Halász High-Dimensional Anti-Concentration Frontier):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 20, Offset 17) -/
def w11_new_104_2_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((20 : ℝ) * M i j + (17 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((20 : ℝ) * M i j + (17 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_new_104_2_spec := by
  intro r c M
  let f (i : Fin r) (j : Fin c) : ℝ := 20 * M i j + 17
  have hR (i : Fin r) : (∑ j : Fin c, f i j)^2 ≤ (c : ℝ) * (∑ j : Fin c, (f i j)^2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin c => (1 : ℝ)) (f i)
  change (∑ i : Fin r, ∑ j : Fin c, f i j)^2 ≤
    (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, (f i j)^2)
  calc
    _ ≤ (r : ℝ) * (∑ i : Fin r, (∑ j : Fin c, f i j)^2) := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin r => (1 : ℝ)) (fun i => ∑ j : Fin c, f i j)
    _ ≤ (r : ℝ) * (∑ i : Fin r, (c : ℝ) * (∑ j : Fin c, (f i j)^2)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hR i) (Nat.cast_nonneg r)
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

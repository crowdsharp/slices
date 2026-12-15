import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-proximal-resolvent-contraction-15-8` — Monotone Operators · Proximal-Point Resolvent Theory):
    Rockafellar Proximal-Point Resolvent Squared Contraction Constant at Gain γμ = 15/8.
    R. T. Rockafellar's (1976) exact squared resolvent contraction factor 1/(1+γμ)² = 64/529 at step gain γμ = 15/8, strictly improving the linear firm-nonexpansiveness bound 1/(1+2γμ) = 4/19. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (d : ℕ) (u v gu gv : Fin d → ℝ),
    ((15 : ℝ) / (8 : ℝ)) * (∑ i : Fin d, (u i - v i) ^ 2) ≤ (∑ i : Fin d, (gu i - gv i) * (u i - v i)) →
    (∑ i : Fin d, (u i - v i) ^ 2) ≤ C * (∑ i : Fin d, ((u i + gu i) - (v i + gv i)) ^ 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (64/529 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro d u v gu gv hmono
  have hterm (i : Fin d) :
      (-161/64 : ℝ) * (u i - v i)^2 + (23/4 : ℝ) * ((gu i - gv i) * (u i - v i)) ≤ ((u i + gu i) - (v i + gv i))^2 := by
    nlinarith only [sq_nonneg ((1 : ℝ) * (gu i - gv i) - (15/8 : ℝ) * (u i - v i))]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hmono' := mul_le_mul_of_nonneg_left hmono (by norm_num : 0 ≤ (23/4 : ℝ))
  nlinarith only [hsum, hmono']

theorem lower_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) : (64/529 : ℝ) ≤ C := by
  have h := hc.2 1 (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) (fun _ => (15/8 : ℝ))
    (fun _ => (0 : ℝ)) (by norm_num [Fin.sum_univ_one])
  norm_num [Fin.sum_univ_one] at h
  linarith only [h]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant

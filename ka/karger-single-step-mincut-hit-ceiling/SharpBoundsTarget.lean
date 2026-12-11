import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Karger Single-Step Random-Edge Min-Cut Hit Probability Cap (cut(S)/E ≤ C / n) (`karger-single-step-mincut-hit-ceiling`):
    Exact sharp constant C = 2 in Karger's single-contraction min-cut hit probability bound. -/
def KargerSingleStepMincutHitCeilingBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (W : Fin n → Fin n → ℝ) (S : Finset (Fin n)) (c : ℝ),
    2 ≤ n → 0 < c →
    (∀ i j : Fin n, 0 ≤ W i j ∧ W i j = W j i) →
    (∀ i : Fin n, c ≤ ∑ j : Fin n, W i j) →
    (∑ i ∈ S, ∑ j ∈ Sᶜ, W i j) ≤ c →
    (∑ i ∈ S, ∑ j ∈ Sᶜ, W i j) / ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, W i j) ≤ C / (n : ℝ)

end SharpBounds

namespace SharpBounds
private theorem degreeSum {n : ℕ} (W : Fin n → Fin n → ℝ) (c : ℝ)
    (hc : ∀ i, c≤∑ j, W i j) : (n:ℝ)*c≤∑ i, ∑ j, W i j := by
  simpa [nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hc i)

theorem target_bound : KargerSingleStepMincutHitCeilingBound (2) := by
  intro n W S c hn hc _ hdeg hcut
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have h := degreeSum W c hdeg
  have ht := (mul_pos hp hc).trans_le h
  apply (div_le_div_iff₀ (mul_pos (by norm_num) ht) hp).2
  nlinarith only [mul_le_mul_of_nonneg_right hcut hp.le,h]
end SharpBounds

#print axioms SharpBounds.target_bound

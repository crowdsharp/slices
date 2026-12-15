import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- @donor: weighted-classical-chsh | Exact classical upper bound for an asymmetric CHSH expression. -/
theorem weighted_classical_chsh (p q a₀ a₁ b₀ b₁ : ℝ)
    (hq : 0 ≤ q) (hqp : q ≤ p)
    (ha₀ : |a₀| ≤ 1) (ha₁ : |a₁| ≤ 1) (hb₀ : |b₀| ≤ 1) (hb₁ : |b₁| ≤ 1) :
    p * (a₀ * b₀ + a₀ * b₁) + q * (a₁ * b₀ - a₁ * b₁) ≤ 2 * p := by
  have hp := hq.trans hqp
  have cross (a b : ℝ) (ha : |a| ≤ 1) : a * b ≤ |b| := by
    calc
      a * b ≤ |a * b| := le_abs_self _
      _ = |a| * |b| := abs_mul _ _
      _ ≤ |b| := mul_le_of_le_one_left (abs_nonneg _) ha
  obtain ⟨hb₀lo, hb₀hi⟩ := abs_le.mp hb₀
  obtain ⟨hb₁lo, hb₁hi⟩ := abs_le.mp hb₁
  have split_bound : |b₀ + b₁| + |b₀ - b₁| ≤ 2 := by
    rcases le_total 0 (b₀ + b₁) with hs | hs <;>
      rcases le_total 0 (b₀ - b₁) with hd | hd
    · rw [abs_of_nonneg hs, abs_of_nonneg hd]
      linarith only [hb₀hi]
    · rw [abs_of_nonneg hs, abs_of_nonpos hd]
      linarith only [hb₁hi]
    · rw [abs_of_nonpos hs, abs_of_nonneg hd]
      linarith only [hb₁lo]
    · rw [abs_of_nonpos hs, abs_of_nonpos hd]
      linarith only [hb₀lo]
  have hs := mul_le_mul_of_nonneg_left (cross a₀ (b₀ + b₁) ha₀) hp
  have hd := mul_le_mul_of_nonneg_left (cross a₁ (b₀ - b₁) ha₁) hq
  calc
    _ = p * (a₀ * (b₀ + b₁)) + q * (a₁ * (b₀ - b₁)) := by ring
    _ ≤ p * |b₀ + b₁| + q * |b₀ - b₁| := add_le_add hs hd
    _ ≤ p * (|b₀ + b₁| + |b₀ - b₁|) := by
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hqp (abs_nonneg _))
    _ ≤ p * 2 := mul_le_mul_of_nonneg_left split_bound hp
    _ = 2 * p := mul_comm _ _

example : (9 : ℝ) * ((1 : ℝ)*1 + 1*1) + 4 * (1*1 - 1*1) ≤ 2*9 :=
  weighted_classical_chsh 9 4 1 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/- @end_donor -/

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-tilted-chsh-classical-bell-11-3` — Quantum Information · Tilted CHSH Bell Inequalities):
    Asymmetric Tilted CHSH Local-Realist Bell Bound for Weights (11, 3).
    Exact classical local-realist Bell ceiling 2 max(w₁, w₂) = 22 for asymmetric CHSH weights (11, 3), strictly below the algebraic no-signaling Popescu–Rohrlich box value 2(w₁+w₂) = 28. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a₀ a₁ b₀ b₁ : ℝ,
    |a₀| ≤ 1 → |a₁| ≤ 1 → |b₀| ≤ 1 → |b₁| ≤ 1 →
    (11 : ℝ) * (a₀ * b₀ + a₀ * b₁) + (3 : ℝ) * (a₁ * b₀ - a₁ * b₁) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (22) := by
  refine ⟨by norm_num, ?_⟩
  intro a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁
  have h := weighted_classical_chsh 11 3 a₀ a₁ b₀ b₁ (by norm_num) (by norm_num) ha₀ ha₁ hb₀ hb₁
  norm_num at h ⊢
  exact h

theorem lower_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) : (22 : ℝ) ≤ C := by
  have hw := hc.2 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hw
  exact hw

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant

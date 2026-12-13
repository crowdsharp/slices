import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- @donor: weighted-classical-chsh-interval | The real weighted CHSH bound for observables in [-1,1]. -/
theorem crowdSharpWeightedCHSHBound (p q a0 a1 b0 b1 : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hqp : q ≤ p)
    (ha0 : |a0| ≤ 1) (ha1 : |a1| ≤ 1) (hb0 : |b0| ≤ 1) (hb1 : |b1| ≤ 1) :
    p * (a0*b0+a0*b1) + q * (a1*b0-a1*b1) ≤ 2*p := by
  have htotal : |b0+b1| + |b0-b1| ≤ 2 := by
    obtain ⟨h0lo,h0hi⟩ := abs_le.mp hb0
    obtain ⟨h1lo,h1hi⟩ := abs_le.mp hb1
    by_cases hs : 0 ≤ b0+b1 <;> by_cases hd : 0 ≤ b0-b1
    · rw [abs_of_nonneg hs, abs_of_nonneg hd]
      linarith only [h0hi]
    · rw [abs_of_nonneg hs, abs_of_nonpos (le_of_not_ge hd)]
      linarith only [h1hi]
    · rw [abs_of_nonpos (le_of_not_ge hs), abs_of_nonneg hd]
      linarith only [h1lo]
    · rw [abs_of_nonpos (le_of_not_ge hs), abs_of_nonpos (le_of_not_ge hd)]
      linarith only [h0lo]
  have hscale (a s : ℝ) (ha : |a| ≤ 1) : a*s ≤ |s| := calc
    _ ≤ |a*s| := le_abs_self _
    _ = |a| * |s| := abs_mul _ _
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (abs_nonneg s)
  calc
    _ = p*(a0*(b0+b1)) + q*(a1*(b0-b1)) := by ring
    _ ≤ p*|b0+b1| + q*|b0-b1| := add_le_add
      (mul_le_mul_of_nonneg_left (hscale a0 _ ha0) hp)
      (mul_le_mul_of_nonneg_left (hscale a1 _ ha1) hq)
    _ ≤ p*|b0+b1| + p*|b0-b1| :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hqp (abs_nonneg _))
    _ = p*(|b0+b1| + |b0-b1|) := (mul_add _ _ _).symm
    _ ≤ 2*p := by
      rw [mul_comm 2 p]
      exact mul_le_mul_of_nonneg_left htotal hp

example (a0 a1 b0 b1 : ℝ)
    (ha0 : |a0| ≤ 1) (ha1 : |a1| ≤ 1) (hb0 : |b0| ≤ 1) (hb1 : |b1| ≤ 1) :
    3 * (a0*b0+a0*b1) + 2 * (a1*b0-a1*b1) ≤ 6 := by
  simpa only [show (2 : ℝ)*3 = 6 by norm_num] using
    crowdSharpWeightedCHSHBound 3 2 a0 a1 b0 b1 (by norm_num) (by norm_num) (by norm_num)
      ha0 ha1 hb0 hb1
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-tilted-chsh-classical-bell-12-11/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-tilted-chsh-classical-bell-12-11` — Quantum Information · Tilted CHSH Bell Inequalities):
    Asymmetric Tilted CHSH Local-Realist Bell Bound for Weights (12, 11).
    Exact classical local-realist Bell ceiling 2 max(w₁, w₂) = 24 for asymmetric CHSH weights (12, 11), strictly below the algebraic no-signaling Popescu–Rohrlich box value 2(w₁+w₂) = 46. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a₀ a₁ b₀ b₁ : ℝ,
    |a₀| ≤ 1 → |a₁| ≤ 1 → |b₀| ≤ 1 → |b₁| ≤ 1 →
    (12 : ℝ) * (a₀ * b₀ + a₀ * b₁) + (11 : ℝ) * (a₁ * b₀ - a₁ * b₁) ≤ C

theorem target_bound : target_pred (24) := by
  refine ⟨by norm_num, ?_⟩
  intro a0 a1 b0 b1 ha0 ha1 hb0 hb1
  simpa only [show (2 : ℝ)*12 = 24 by norm_num] using
    crowdSharpWeightedCHSHBound 12 11 a0 a1 b0 b1 (by norm_num) (by norm_num) (by norm_num)
      ha0 ha1 hb0 hb1

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

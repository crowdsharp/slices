import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Le Cam Bhattacharyya-Squared Plus Total-Variation-Squared Sharp Ceiling (BC² + TV² ≤ 1) (`le-cam-affinity-plus-tv-squared-cap`):
    Sharp upper bound 1 on BC(P, Q)² + TV(P, Q)² across all probability measures. -/
def target_prop (C : ℝ) : Prop :=
  ∀ {n : ℕ} (p q : Fin n → ℝ),
    (∀ i, 0 ≤ p i ∧ 0 ≤ q i) →
    (∑ i : Fin n, p i = 1) →
    (∑ i : Fin n, q i = 1) →
    (∑ i : Fin n, Real.sqrt (p i * q i)) ^ 2 +
      ((1 / 2 : ℝ) * ∑ i : Fin n, |p i - q i|) ^ 2 ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (1) := by
  intro n p q hpq hp hq
  let a (i : Fin n) := Real.sqrt (p i)
  let b (i : Fin n) := Real.sqrt (q i)
  let A : ℝ := ∑ i, Real.sqrt (p i * q i)
  have aa (i) : a i ^ 2 = p i := Real.sq_sqrt (hpq i).1
  have bb (i) : b i ^ 2 = q i := Real.sq_sqrt (hpq i).2
  have ab (i) : a i * b i = Real.sqrt (p i * q i) := (Real.sqrt_mul (hpq i).1 _).symm
  have hprod (i) : |a i - b i| * (a i + b i) = |p i - q i| := by
    rw [← abs_of_nonneg (show 0 ≤ a i + b i from add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← abs_mul]
    congr 1
    nlinarith only [aa i, bb i]
  have hminus : (∑ i, |a i - b i| ^ 2) = 2 - 2 * A := by
    calc
      _ = ∑ i, (p i + q i - 2 * Real.sqrt (p i * q i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [sq_abs, ← ab i, ← aa i, ← bb i]
        ring
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hq, A]; ring
  have hplus : (∑ i, (a i + b i) ^ 2) = 2 + 2 * A := by
    calc
      _ = ∑ i, (p i + q i + 2 * Real.sqrt (p i * q i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← ab i, ← aa i, ← bb i]
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hp, hq, A]; ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |a i - b i|) (fun i => a i + b i)
  simp only [hprod, hminus, hplus] at cs
  change A ^ 2 + ((1 / 2 : ℝ) * ∑ i, |p i - q i|) ^ 2 ≤ 1
  nlinarith only [cs]
end SharpBounds

#print axioms SharpBounds.target_bound

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Le Cam Bhattacharyya-Affinity vs. Total-Variation Unit-Disk Inequality (BC(P, Q)² + TV(P, Q)² ≤ 1) (`lemma-le-cam-bhattacharyya-tv-circle-bound`): Proves Le Cam's fundamental inequality BC(P, Q)² + TV(P, Q)² ≤ 1 on finite probability distributions via Cauchy–Schwarz on |p_i − q_i| = |√p_i − √q_i|(√p_i + √q_i). -/
def lemma_le_cam_bhattacharyya_tv_circle_bound_spec : Prop :=
  ∀ {n : ℕ} (p q : Fin n → ℝ),
    (∀ i, 0 ≤ p i ∧ 0 ≤ q i) →
    (∑ i : Fin n, p i = 1) →
    (∑ i : Fin n, q i = 1) →
    (∑ i : Fin n, Real.sqrt (p i * q i)) ^ 2 +
      ((1 / 2 : ℝ) * ∑ i : Fin n, |p i - q i|) ^ 2 ≤ 1

theorem target_lemma : lemma_le_cam_bhattacharyya_tv_circle_bound_spec := by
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

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

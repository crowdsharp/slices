import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under he/b58-hellinger-tv-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Hellinger–TV Upper Bound:
    `TV(P, Q)² ≤ C · (1 - (∑ √(p_i q_i))²)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
    (∑ i : Fin n, p i) = 1 → (∑ i : Fin n, q i) = 1 →
    ((∑ i : Fin n, |p i - q i|) / 2) ^ 2 ≤ C * (1 - (∑ i : Fin n, Real.sqrt (p i * q i)) ^ 2)

theorem target_bound : target_pred (1) := by
  intro n p q hp hq hpSum hqSum
  let A (i : Fin n) := |Real.sqrt (p i) - Real.sqrt (q i)|
  let B (i : Fin n) := Real.sqrt (p i) + Real.sqrt (q i)
  let L := ∑ i : Fin n, Real.sqrt (p i * q i)
  have hprod (i : Fin n) : A i * B i = |p i - q i| := by
    have h : p i - q i =
        (Real.sqrt (p i) - Real.sqrt (q i)) * (Real.sqrt (p i) + Real.sqrt (q i)) := by
      nlinarith [Real.sq_sqrt (hp i), Real.sq_sqrt (hq i)]
    rw [h, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have ha (i : Fin n) : (A i)^2 = p i + q i - 2 * Real.sqrt (p i * q i) := by
    simp only [A, sq_abs, Real.sqrt_mul (hp i)]
    nlinarith [Real.sq_sqrt (hp i), Real.sq_sqrt (hq i)]
  have hb (i : Fin n) : (B i)^2 = p i + q i + 2 * Real.sqrt (p i * q i) := by
    simp only [B, Real.sqrt_mul (hp i)]
    nlinarith [Real.sq_sqrt (hp i), Real.sq_sqrt (hq i)]
  have hA : (∑ i, (A i)^2) = 2 - 2*L := by
    simp only [ha, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hpSum, hqSum, L]
    ring
  have hB : (∑ i, (B i)^2) = 2 + 2*L := by
    simp only [hb, Finset.sum_add_distrib, ← Finset.mul_sum, hpSum, hqSum, L]
    ring
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A B
  simp only [hprod, hA, hB] at hc
  change ((∑ i, |p i - q i|) / 2) ^ 2 ≤ 1 * (1 - L^2)
  nlinarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

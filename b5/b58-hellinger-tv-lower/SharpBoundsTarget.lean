module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/he/b58-hellinger-tv-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Hellinger–TV Lower Bound:
    `1 - ∑ √(p_i q_i) ≤ C · TV(P, Q)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
    (∑ i : Fin n, p i) = 1 → (∑ i : Fin n, q i) = 1 →
    1 - (∑ i : Fin n, Real.sqrt (p i * q i)) ≤ C * ((∑ i : Fin n, |p i - q i|) / 2)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n p q hp hq hp1 hq1
  rw [one_mul]
  have h := Finset.sum_le_sum (s := Finset.univ) (g := fun i : Fin n => |p i - q i|)
    (f := fun i : Fin n => p i + q i - 2 * Real.sqrt (p i * q i)) (fun i _ => by
      have hs := Real.sq_sqrt (mul_nonneg (hp i) (hq i))
      rcases le_total (p i) (q i) with h | h
      · have hm : p i ≤ Real.sqrt (p i * q i) := by
          apply (sq_le_sq₀ (hp i) (Real.sqrt_nonneg _)).mp
          rw [hs, pow_two]
          exact mul_le_mul_of_nonneg_left h (hp i)
        rw [abs_of_nonpos (sub_nonpos.mpr h)]
        linarith only [hm]
      · have hm : q i ≤ Real.sqrt (p i * q i) := by
          apply (sq_le_sq₀ (hq i) (Real.sqrt_nonneg _)).mp
          rw [hs, pow_two]
          exact mul_le_mul_of_nonneg_right h (hq i)
        rw [abs_of_nonneg (sub_nonneg.mpr h)]
        linarith only [hm])
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, hq1] at h
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

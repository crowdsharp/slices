module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b58-le-cam-two-point/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Le Cam's Two-Point Hypothesis Testing Bound:
    for any test `t : Fin n → ℝ` with `t i ∈ [0, 1]`,
    `C · (1 - TV(P, Q)) ≤ ∑ p_i (1 - t_i) + ∑ q_i t_i` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p q t : Fin n → ℝ),
    (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) → (∀ i, 0 ≤ t i ∧ t i ≤ 1) →
    (∑ i : Fin n, p i) = 1 → (∑ i : Fin n, q i) = 1 →
    C * (1 - (∑ i : Fin n, |p i - q i|) / 2) ≤ ∑ i : Fin n, (p i * (1 - t i) + q i * t i)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n p q t hp hq ht hp1 hq1
  rw [one_mul]
  have hd (i : Fin n) : p i + q i - |p i-q i| ≤ 2 * (p i * (1-t i)+q i*t i) := by
    rcases le_total (p i) (q i) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (ht i).1]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (ht i).2)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, hq1] at h
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bh/b58-bhattacharyya-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Bhattacharyya Coefficient Ceiling:
    `∑ √(p_i q_i) ≤ C` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
    (∑ i : Fin n, p i) = 1 → (∑ i : Fin n, q i) = 1 →
    (∑ i : Fin n, Real.sqrt (p i * q i)) ≤ C

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n p q hp hq hp1 hq1
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (r := fun i => Real.sqrt (p i * q i)) (f := p) (g := q) Finset.univ
    (fun i _ => hp i) (fun i _ => hq i)
    (fun i _ => (Real.sq_sqrt (mul_nonneg (hp i) (hq i))).le)
  rw [hp1,hq1,one_mul] at h
  nlinarith only [h, sq_nonneg ((∑ i : Fin n, Real.sqrt (p i * q i)) - 1)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

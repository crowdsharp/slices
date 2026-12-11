module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b58-chi2-ge-kl/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Chi-Squared Dominance over KL Divergence:
    `∑ p_i log(p_i / q_i) ≤ C · ∑ (p_i - q_i)² / q_i` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i, 0 < p i) → (∀ i, 0 < q i) →
    (∑ i : Fin n, p i) = 1 → (∑ i : Fin n, q i) = 1 →
    (∑ i : Fin n, p i * Real.log (p i / q i)) ≤ C * ∑ i : Fin n, (p i - q i) ^ 2 / q i

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n p q hp hq hp1 hq1
  rw [one_mul]
  calc
    (∑ i : Fin n, p i * Real.log (p i / q i)) ≤
        ∑ i : Fin n, ((p i - q i)^2 / q i + (p i - q i)) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        p i * Real.log (p i / q i) ≤ p i * (p i / q i - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hp i) (hq i))) (hp i).le
        _ = _ := by field_simp [(hq i).ne'] <;> ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1, hq1, sub_self, add_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

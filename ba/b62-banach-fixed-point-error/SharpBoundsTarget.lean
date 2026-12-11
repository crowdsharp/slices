module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ba/b62-banach-fixed-point-error/ (exclude .lake/) -/


namespace SharpBounds

/-- Geometric tail bound powering Banach's contraction error estimate: `∀ q ∈ [0, 1), ∀ N, ∑_{k<N} q^k ≤ C / (1 - q)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (q : ℝ) (N : ℕ), 0 ≤ q → q < 1 →
    ∑ k ∈ Finset.range N, q ^ k ≤ C / (1 - q)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro q n hq hq'
  have ht (j : ℕ) : (∑ k ∈ Finset.range j, q ^ k) * (1 - q) = 1 - q ^ j := by
    induction j with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_mul, pow_zero, sub_self]
    | succ j ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ] <;> ring
  apply (le_div_iff₀ (sub_pos.mpr hq')).mpr
  rw [ht]
  linarith only [pow_nonneg hq n]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w6/w6-mengoli-series-ceiling-one/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Ceiling of Mengoli's Telescoping Series (∑_{k=1}^n 1/(k(k+1)) ≤ C = 1) (`w6-mengoli-series-ceiling-one`):
    Exact supremum 1 of Mengoli's partial sums n/(n+1) across all n ∈ ℕ. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) ≤ C

private theorem mengoli_term (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) = 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  field_simp
  ring

private theorem mengoli_sum (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, mengoli_term (n+1) (by omega)]
    push_cast
    field_simp
    <;> ring

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, fun n => ?_⟩
  rw [mengoli_sum]
  exact (div_le_one₀ (by positivity)).2 (by linarith)

end SharpBounds

#print axioms SharpBounds.target_bound

module

public import Mathlib.Algebra.BigOperators.Fin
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pt/b68-ptolemy-hilbert-1d/ (exclude .lake/) -/


namespace SharpBounds

/-- 1D Ptolemy inequality `|a - c| * |b - d| ≤ C * (|a - b| * |c - d| + |a - d| * |b - c|)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b c d : ℝ, |a - c| * |b - d| ≤ C * (|a - b| * |c - d| + |a - d| * |b - c|)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro a b c d
  simp only [one_mul, ← abs_mul]
  rw [show (a - c) * (b - d) = (a - b) * (c - d) + (a - d) * (b - c) by ring]
  exact abs_add_le _ _

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

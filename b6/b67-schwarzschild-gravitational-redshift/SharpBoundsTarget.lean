module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sc/b67-schwarzschild-gravitational-redshift/ (exclude .lake/) -/


namespace SharpBounds

/-- Schwarzschild gravitational redshift factor `√(1 - rs / r) ≤ C` for `0 < rs < r` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ rs r : ℝ, 0 < rs → rs < r → Real.sqrt (1 - rs / r) ≤ C

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num,?_⟩
  intro s r hs hr
  rw [Real.sqrt_le_iff]
  exact ⟨by norm_num,by nlinarith only [div_nonneg hs.le (hs.trans hr).le]⟩

end SharpBounds

#print axioms SharpBounds.target_bound

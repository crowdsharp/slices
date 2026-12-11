import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under be/b69-beatty-rayleigh-golden/ (exclude .lake/) -/


namespace SharpBounds

/-- Golden Beatty complementarity `|1/φ + 1/φ^2 - 1| ≤ C` for `φ = (1 + √5)/2` (`C = 0`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  (∑ j ∈ Finset.range 4, (1 : ℕ)) = 4 ∧
  (|1 / φ + 1 / (φ ^ 2) - 1| ≤ C)

theorem target_bound : target_pred (0) := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h2 : 2 < Real.sqrt 5 := by nlinarith only [hs, Real.sqrt_nonneg 5]
  have hφ : 1 < φ := by dsimp only [φ]; linarith
  have hq : φ^2 = φ+1 := by dsimp only [φ]; nlinarith only [hs]
  have hz : φ ≠ 0 := by linarith
  have hinv : 1/φ + 1/φ^2 = 1 := by
    field_simp [hz]
    nlinarith only [hq]
  refine ⟨by decide, ?_⟩
  change |1/φ + 1/φ^2-1| ≤ 0
  rw [hinv, sub_self, abs_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

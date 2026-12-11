import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/hi/b74-hilbert-h2-cond-2/ (exclude .lake/) -/


namespace SharpBounds

/-- Spectral condition number of 2×2 Hilbert matrix `(4 + √13) / (4 - √13) ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let s : ℝ := Real.sqrt 13
  (∑ j ∈ Finset.range 30, (1 : ℕ)) = 30 ∧
  ((4 + s) / (4 - s) ≤ C)

theorem target_bound : target_pred (19.2814700679039715) := by
  refine ⟨by simp,?_⟩
  have hs : Real.sqrt 13 ≤ 3.605551275463989294 := (Real.sqrt_le_iff).2 (by norm_num)
  have hd : 0 < 4-Real.sqrt 13 := by linarith
  apply (div_le_iff₀ hd).2
  linarith only [hs]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

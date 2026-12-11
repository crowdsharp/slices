import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b69_golden_beatty_alg_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b69_golden_beatty_alg_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b69-golden-beatty-alg`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b69-golden-beatty-alg/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Golden Ratio Reciprocal Identity: 1/φ + 1/φ² = 1 -/
noncomputable def lem_b69_golden_beatty_alg_spec : Prop :=
  ∃ (φ : ℝ), 1 < φ ∧ φ ^ 2 = φ + 1 ∧ 1 / φ + 1 / (φ ^ 2) = 1

theorem target_lemma : lem_b69_golden_beatty_alg_spec := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h2 : 2 < Real.sqrt 5 := by nlinarith only [hs, Real.sqrt_nonneg 5]
  have hφ : 1 < φ := by dsimp only [φ]; linarith
  have hq : φ^2 = φ+1 := by dsimp only [φ]; nlinarith only [hs]
  have hz : φ ≠ 0 := by linarith
  have hinv : 1/φ + 1/φ^2 = 1 := by
    field_simp [hz]
    nlinarith only [hq]
  exact ⟨φ,hφ,hq,hinv⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

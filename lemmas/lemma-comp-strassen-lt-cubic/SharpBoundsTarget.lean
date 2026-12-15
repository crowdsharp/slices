import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_comp_strassen_lt_cubic_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_comp_strassen_lt_cubic_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-comp-strassen-lt-cubic`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-comp-strassen-lt-cubic/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Strassen Matrix Multiplication Beats Cubic: log₂(7) < 3. -/
noncomputable def lemma_comp_strassen_lt_cubic_spec : Prop :=
  Real.log (7 : ℝ) / Real.log (2 : ℝ) < 3

theorem target_lemma : lemma_comp_strassen_lt_cubic_spec := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (div_lt_iff₀ hp).2
  have he : Real.log (8:ℝ) = 3 * Real.log 2 := by
    simpa only [show (2:ℝ)^3 = 8 by norm_num, Nat.cast_ofNat] using Real.log_pow (2:ℝ) 3
  rw [← he]
  exact Real.log_lt_log (by norm_num) (by norm_num)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_comp_alphatensor_beats_strassen_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_comp_alphatensor_beats_strassen_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-comp-alphatensor-beats-strassen`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-comp-alphatensor-beats-strassen/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- AlphaTensor 4×4 Rank 47 Beats Strassen: log₄(47) < log₂(7). -/
noncomputable def lemma_comp_alphatensor_beats_strassen_spec : Prop :=
  Real.log (47 : ℝ) / Real.log (4 : ℝ) < Real.log (7 : ℝ) / Real.log (2 : ℝ)

theorem target_lemma : lemma_comp_alphatensor_beats_strassen_spec := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : Real.log (4:ℝ) = 2*Real.log 2 := by
    simpa only [show (2:ℝ)^2 = 4 by norm_num,Nat.cast_ofNat] using Real.log_pow (2:ℝ) 2
  have h49 : Real.log (49:ℝ) = 2*Real.log 7 := by
    simpa only [show (7:ℝ)^2 = 49 by norm_num,Nat.cast_ofNat] using Real.log_pow (7:ℝ) 2
  unfold lemma_comp_alphatensor_beats_strassen_spec
  rw [h4]
  apply (div_lt_div_iff₀ (mul_pos (by norm_num) hp) hp).2
  rw [← mul_assoc (Real.log 7) 2 (Real.log 2),mul_comm (Real.log 7) 2,← h49]
  exact mul_lt_mul_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num)) hp

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

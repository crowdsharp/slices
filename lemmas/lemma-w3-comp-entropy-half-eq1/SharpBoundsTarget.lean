import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w3_comp_entropy_half_eq1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w3_comp_entropy_half_eq1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w3-comp-entropy-half-eq1`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w3-comp-entropy-half-eq1/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Maximum Shannon Binary Entropy H₂(1/2) = 1 Bit. -/
noncomputable def lemma_w3_comp_entropy_half_eq1_spec : Prop :=
  -((1 / 2 : ℝ) * (Real.log (1 / 2 : ℝ) / Real.log 2) + (1 / 2 : ℝ) * (Real.log (1 / 2 : ℝ) / Real.log 2)) = 1

theorem target_lemma : lemma_w3_comp_entropy_half_eq1_spec := by
  unfold lemma_w3_comp_entropy_half_eq1_spec
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_one, zero_sub, neg_div, div_self hlog]
  norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

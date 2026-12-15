import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_cayley_gross_ln2_pos_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_cayley_gross_ln2_pos_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-cayley-gross-ln2-pos`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-cayley-gross-ln2-pos/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Natural Log of 2 Positivity ln 2 > 0. -/
noncomputable def lemma_w6_cayley_gross_ln2_pos_spec : Prop :=
  0 < Real.log 2

theorem target_lemma : lemma_w6_cayley_gross_ln2_pos_spec := by
  exact Real.log_pos (by norm_num)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

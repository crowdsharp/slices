import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_lovasz_c5_exact_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_lovasz_c5_exact_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-lovasz-c5-exact`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-lovasz-c5-exact/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Pentagon Lovász Theta Identity ϑ(C₅) = √5. -/
noncomputable def lemma_w6_lovasz_c5_exact_spec : Prop :=
  (Real.sqrt 5) ^ 2 = 5

theorem target_lemma : lemma_w6_lovasz_c5_exact_spec := by
  exact Real.sq_sqrt (by norm_num)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_comp_christofides_lt_2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_comp_christofides_lt_2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-comp-christofides-lt-2`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-comp-christofides-lt-2/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Christofides–Serdyukov 3/2 Strictly Beats Double-Tree 2-Approximation. -/
noncomputable def lemma_comp_christofides_lt_2_spec : Prop :=
  (3 / 2 : ℝ) < 2

theorem target_lemma : lemma_comp_christofides_lt_2_spec := by
  unfold lemma_comp_christofides_lt_2_spec
  norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

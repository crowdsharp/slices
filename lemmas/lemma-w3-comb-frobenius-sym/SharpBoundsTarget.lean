import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w3_comb_frobenius_sym_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w3_comb_frobenius_sym_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w3-comb-frobenius-sym`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w3-comb-frobenius-sym/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Symmetry of Sylvester Frobenius Formula g(a, b) = g(b, a). -/
noncomputable def lemma_w3_comb_frobenius_sym_spec : Prop :=
  ∀ a b : ℤ, a * b - a - b = b * a - b - a

theorem target_lemma : lemma_w3_comb_frobenius_sym_spec := by
  intro a b
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

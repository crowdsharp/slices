import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w5_nt_gauss_circle_r0_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w5_nt_gauss_circle_r0_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w5-nt-gauss-circle-r0`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w5-nt-gauss-circle-r0/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Zero-Radius Gauss Circle Contains Only the Origin: N(0) = 1. -/
noncomputable def lemma_w5_nt_gauss_circle_r0_spec : Prop :=
  (Finset.filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 ≤ 0) ((Finset.Icc 0 0) ×ˢ (Finset.Icc 0 0))).card = 1

theorem target_lemma : lemma_w5_nt_gauss_circle_r0_spec := by
  unfold lemma_w5_nt_gauss_circle_r0_spec
  decide +kernel

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

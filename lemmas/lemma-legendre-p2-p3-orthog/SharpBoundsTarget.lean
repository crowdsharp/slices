import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_legendre_p2_p3_orthog_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_legendre_p2_p3_orthog_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-legendre-p2-p3-orthog`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-legendre-p2-p3-orthog/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Legendre Orthogonality: ∫_{-1}^1 P_2(x) P_3(x) dx = 0 -/
noncomputable def lemma_legendre_p2_p3_orthog_spec : Prop :=
  (∫ x in (-1 : ℝ)..(1 : ℝ), ((3 * x ^ 2 - 1) / 2) * ((5 * x ^ 3 - 3 * x) / 2)) = 0

theorem target_lemma : lemma_legendre_p2_p3_orthog_spec := by
  unfold lemma_legendre_p2_p3_orthog_spec
  let f : ℝ → ℝ := fun x => ((3 * x ^ 2 - 1) / 2) * ((5 * x ^ 3 - 3 * x) / 2)
  change (∫ x in (-1 : ℝ)..(1 : ℝ), f x) = 0
  have hodd (x : ℝ) : f (-x) = -f x := by
    dsimp only [f]
    ring
  have hflip := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := (1 : ℝ)) f
  simp only [hodd, neg_neg, intervalIntegral.integral_neg] at hflip
  linarith

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

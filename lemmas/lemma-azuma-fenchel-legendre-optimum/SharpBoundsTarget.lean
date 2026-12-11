/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_azuma_fenchel_legendre_optimum/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Azuma–Gaussian Fenchel–Legendre Minimum (min_{s > 0} (−s t + s² V / 2) = −t² / (2 V)) (`lemma-azuma-fenchel-legendre-optimum`): Evaluating s = t / V completes the square s² V / 2 − s t = −t² / (2V), optimizing the Markov–Chernoff exponential bound. -/
def lemma_azuma_fenchel_legendre_optimum_spec : Prop :=
  ∀ (t V : ℝ),
    0 < t → 0 < V →
    (∃ s : ℝ, 0 < s ∧ -s * t + ((s ^ 2) * V) / 2 = -(t ^ 2) / (2 * V)) ∧
    (∀ s : ℝ, -(t ^ 2) / (2 * V) ≤ -s * t + ((s ^ 2) * V) / 2)

theorem target_lemma : lemma_azuma_fenchel_legendre_optimum_spec := by
  intro t V ht hV
  refine ⟨⟨t/V, div_pos ht hV, ?_⟩, ?_⟩
  · field_simp [hV.ne']
    ring
  · intro s
    have he : (-s*t+s^2*V/2) - (-(t^2)/(2*V)) = (V/2)*(s-t/V)^2 := by
      field_simp [hV.ne']
      ring
    exact sub_nonneg.mp (he ▸ mul_nonneg (by linarith) (sq_nonneg (s-t/V)))

#print axioms target_lemma

end CrowdSharp.Lemmas

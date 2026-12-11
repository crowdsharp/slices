/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-li-positivity-rh/ -/

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Group.Basic

namespace CrowdSharp.Lemmas

/-- Geometric core of Li's criterion: |1 - 1/ρ| = 1 iff Re(ρ) = 1/2 (for ρ ≠ 0). -/
def bridge_li_unit_circle_spec : Prop :=
  ∀ ρ : ℂ, ρ ≠ 0 →
    (‖1 - 1 / ρ‖ = 1 ↔ ρ.re = (1 : ℝ) / 2)

theorem target_lemma : bridge_li_unit_circle_spec := by
  intro ρ hρ
  have h : 1 - 1 / ρ = (ρ - 1) / ρ := by
    rw [sub_div, div_self hρ]
  rw [h, Complex.norm_div, div_eq_iff (norm_ne_zero_iff.mpr hρ), one_mul]
  constructor
  · intro he
    have hh := congrArg (fun r : ℝ => r ^ 2) he
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero] at hh
    nlinarith only [hh]
  · intro he
    have hh : ‖ρ - 1‖ ^ 2 = ‖ρ‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, sub_zero, he]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp hh

#print axioms target_lemma

end CrowdSharp.Lemmas

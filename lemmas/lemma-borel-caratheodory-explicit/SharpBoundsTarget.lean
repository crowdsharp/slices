/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-borel-caratheodory-explicit/ -/

import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Module.RCLike.Real

namespace CrowdSharp.Lemmas

/-- Explicit Borel–Carathéodory inequality on concentric disks 0 < r < R. -/
def borel_caratheodory_spec : Prop :=
  ∀ (f : ℂ → ℂ) (r R M : ℝ),
    0 < r → r < R →
    DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) R) →
    (∀ z ∈ Metric.sphere (0 : ℂ) R, (f z).re ≤ M) →
    ∀ z ∈ Metric.closedBall (0 : ℂ) r,
      ‖f z‖ ≤ (2 * r / (R - r)) * max M 0 + ((R + r) / (R - r)) * ‖f 0‖

theorem target_lemma : borel_caratheodory_spec := by
  intro f r R M hr hrr hf hM z hz
  have hR : 0 < R := hr.trans hrr
  have hfexp : DifferentiableOn ℂ (fun x => Complex.exp (f x)) (Metric.closedBall 0 R) :=
    Complex.differentiable_exp.differentiableOn.comp hf (fun _ _ => Set.mem_univ _)
  have hfexp' : DiffContOnCl ℂ (fun x => Complex.exp (f x)) (Metric.ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hR.ne']
    exact hfexp
  have hfr (x : ℂ) (hx : x ∈ Metric.ball 0 R) : (f x).re ≤ M := by
    have hb := Complex.norm_le_of_forall_mem_frontier_norm_le
      Metric.isBounded_ball hfexp' (C := Real.exp M) ?_ (subset_closure hx)
    · simpa only [Complex.norm_exp, Real.exp_le_exp] using hb
    · intro w hw
      simpa only [Complex.norm_exp, Real.exp_le_exp] using (hM w (Metric.frontier_ball_subset_sphere hw))
  have hz' : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hzR : z ∈ Metric.ball (0 : ℂ) R := by simpa [Metric.mem_ball, dist_zero_right] using hz'.trans_lt hrr
  have hd : 0 < R - r := sub_pos.mpr hrr
  have hdz : 0 < R - ‖z‖ := sub_pos.mpr (hz'.trans_lt hrr)
  have hcoef : 0 < 2 * r / (R - r) := by positivity
  apply le_of_forall_pos_le_add
  intro ε hε
  let m := max M 0 + ε / (2 * r / (R - r))
  have hm : 0 < m := add_pos_of_nonneg_of_pos (le_max_right _ _) (div_pos hε hcoef)
  have hfm : Set.MapsTo f (Metric.ball 0 R) {w | w.re ≤ m} :=
    fun w hw => (hfr w hw).trans ((le_max_left _ _).trans (le_add_of_nonneg_right (div_nonneg hε.le hcoef.le)))
  have hmain := Complex.borelCaratheodory hm (hf.mono Metric.ball_subset_closedBall) hfm hR hzR
  have hc1 : 2 * m * ‖z‖ / (R - ‖z‖) ≤ 2 * m * r / (R - r) := by
    calc
      _ ≤ 2 * m * r / (R - ‖z‖) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz' (by positivity)) hdz.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hd (by linarith)
  have hc2 : ‖f 0‖ * (R + ‖z‖) / (R - ‖z‖) ≤ ‖f 0‖ * (R + r) / (R - r) := by
    gcongr
  have ha : 2 * m * r / (R - r) = (2 * r / (R - r)) * max M 0 + ε := by
    dsimp [m]
    field_simp
    <;> ring
  have hh := add_le_add hc1 hc2
  rw [ha] at hh
  calc
    _ ≤ _ := hmain
    _ ≤ (2 * r / (R-r)) * max M 0 + ε + ‖f 0‖ * (R+r) / (R-r) := hh
    _ = _ := by ring

#print axioms target_lemma

end CrowdSharp.Lemmas

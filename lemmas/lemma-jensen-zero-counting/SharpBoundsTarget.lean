import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Explicit Jensen upper bound on the number of zeros in a disk of radius r < R. -/
def jensen_zero_counting_spec : Prop :=
  ∀ (f : ℂ → ℂ) (r R M : ℝ) (Z : Finset ℂ),
    0 < r → r < R → 0 < ‖f 0‖ → 0 < M →
    DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) R) →
    (∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ M) →
    (∀ z ∈ Z, z ∈ Metric.closedBall (0 : ℂ) r ∧ f z = 0) →
    (Z.card : ℝ) ≤ (Real.log M - Real.log ‖f 0‖) / Real.log (R / r)

open Metric Set Filter MeromorphicOn
open scoped Topology

theorem target_lemma : jensen_zero_counting_spec := by
  classical
  intro f r R M Z hr hrR h0 hM hd hb hz
  let g (z : ℂ) := f z / (M : ℂ)
  have hg_norm (z) : ‖g z‖ = ‖f z‖ / M := by simp [g, norm_div, abs_of_pos hM]
  have hg0 : g 0 ≠ 0 := div_ne_zero (norm_pos_iff.mp h0) (by exact_mod_cast hM.ne')
  have hgD : DifferentiableOn ℂ g (closedBall 0 R) := hd.div_const _
  have hgA := (hgD.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  have center : (0:ℂ) ∈ ball 0 R := mem_ball_self (hr.trans hrR)
  have hgB (z : ℂ) (hzR : z ∈ closedBall 0 R) : ‖g z‖ ≤ 1 := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hgD.diffContOnCl_ball Subset.rfl)
    · rw [frontier_ball 0 (hr.trans hrR).ne']
      intro w hw
      rw [hg_norm, div_le_one hM]
      exact hb w hw
    · rwa [closure_ball 0 (hr.trans hrR).ne']
  have hAr := hgA.mono (closedBall_subset_ball hrR)
  let D := divisor g (closedBall 0 r)
  have hsupp := D.finiteSupport (isCompact_closedBall 0 r)
  have hcard : (Z.card : ℤ) ≤ ∑ᶠ z, D z := by
    let S := Z ∪ hsupp.toFinset
    rw [finsum_eq_sum_of_support_subset _ (s := S) (fun z hz => Finset.mem_union_right _ (hsupp.mem_toFinset.mpr hz))]
    calc
      _ = ∑ _z ∈ Z, (1 : ℤ) := by simp
      _ ≤ ∑ z ∈ Z, D z := by
        apply Finset.sum_le_sum
        intro z hzZ
        obtain ⟨hzr,hzf⟩ := hz z hzZ
        have hzb := closedBall_subset_ball hrR hzr
        have ho0 := (hgA 0 center).analyticOrderAt_eq_zero.mpr hg0
        have hnt := hgA.analyticOrderAt_ne_top_of_isPreconnected (convex_ball (0:ℂ) R).isPreconnected center hzb (by simp [ho0])
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnt
        have hnz : n ≠ 0 := by
          intro en
          have hord : analyticOrderAt g z = 0 := by simpa [en] using hn.symm
          exact ((hgA z hzb).analyticOrderAt_eq_zero.mp hord) (by simp [g,hzf])
        change 1 ≤ divisor g (closedBall 0 r) z
        rw [hAr.divisor_apply hzr, ← hn]
        simpa using (show (1:ℤ) ≤ n by omega)
      _ ≤ ∑ z ∈ S, D z := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun i _ _ => hAr.divisor_nonneg i)
  have bound (t : ℝ) (hrt : r < t) (htR : t < R) :
      (Z.card : ℝ) * Real.log (t / r) ≤ Real.log M - Real.log ‖f 0‖ := by
    have hat := hgA.mono (closedBall_subset_ball htR)
    have jt := AnalyticOnNhd.sum_divisor_le (f := g) (c := 0) (r := r) (R := t)
      (M := 1) (by rwa [abs_of_pos hr]) (by simpa [abs_of_pos hr, abs_of_pos (hr.trans hrt)] using hrt)
      le_rfl (by simpa [abs_of_pos (hr.trans hrt)] using hat) hg0 (by
        rw [abs_of_pos (hr.trans hrt)]
        exact fun w hw => hgB w (closedBall_subset_closedBall htR.le (sphere_subset_closedBall hw)))
    rw [abs_of_pos hr] at jt
    have lower : (Z.card : ℝ) ≤ ((∑ᶠ z, D z : ℤ) : ℝ) := by exact_mod_cast hcard
    have comb := (le_div_iff₀ (Real.log_pos ((one_lt_div hr).mpr hrt))).mp (lower.trans jt)
    rw [hg_norm, Real.log_div (by norm_num) (div_pos h0 hM).ne', Real.log_one, Real.log_div h0.ne' hM.ne'] at comb
    linarith
  apply (le_div_iff₀ (Real.log_pos ((one_lt_div hr).mpr hrR))).mpr
  have continuous : ContinuousAt (fun t : ℝ => (Z.card:ℝ) * Real.log (t/r)) R := by
    have hRr : R / r ≠ 0 := (div_pos (hr.trans hrR) hr).ne'
    fun_prop (disch := first | assumption | positivity)
  apply le_of_tendsto (continuous.continuousWithinAt (s := Iio R))
  filter_upwards [Ioo_mem_nhdsLT hrR] with t ht
  exact bound t ht.1 ht.2

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

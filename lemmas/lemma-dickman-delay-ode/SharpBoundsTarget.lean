import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Integral recurrence form of the Dickman delay-differential equation for any continuous solution on [0, ∞). -/
def dickman_delay_ode_spec : Prop :=
  ∀ (ρ : ℝ → ℝ),
    ContinuousOn ρ (Set.Ici 0) →
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ρ u = 1) →
    (∀ u > (1 : ℝ), u * ρ u = ∫ t in Set.Icc (u - 1) u, ρ t) →
    ∀ u > (1 : ℝ), HasDerivAt ρ (-ρ (u - 1) / u) u

theorem target_lemma : dickman_delay_ode_spec := by
  intro ρ cont base recur u hu
  let F (x : ℝ) := ρ (max x 0)
  have hF : Continuous F := cont.comp_continuous (continuous_id.max continuous_const) (fun x => (show (0:ℝ) ≤ max x 0 from le_max_right x 0))
  let G (x : ℝ) := ∫ t in (0:ℝ)..x,F t
  have hG (x : ℝ) : HasDerivAt G (F x) x := intervalIntegral.integral_hasDerivAt_right
    (hF.intervalIntegrable _ _) hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have eqn (x : ℝ) (hx : 1<x) : G x-G (x-1)=x*ρ x := by
    have hd := intervalIntegral.integral_add_adjacent_intervals (μ:=MeasureTheory.volume) (hF.intervalIntegrable (0:ℝ) (x-1)) (hF.intervalIntegrable (x-1) x)
    rw [recur x hx,MeasureTheory.integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : x-1≤x)]
    have he : (∫ t in x-1..x,F t) = ∫ t in x-1..x,ρ t := intervalIntegral.integral_congr (fun t ht => by
      rw [Set.uIcc_of_le (by linarith : x-1≤x)] at ht
      simp [F,max_eq_left (by linarith [ht.1] : 0≤t)])
    dsimp [G]
    linarith
  have hu0 : u≠0 := by linarith
  have hD := ((hG u).sub ((hG (u-1)).comp u ((hasDerivAt_id u).sub_const 1))).div (hasDerivAt_id u) hu0
  have he : ρ =ᶠ[nhds u] (fun x => (G x-G (x-1))/x) := by
    filter_upwards [lt_mem_nhds hu] with x hx
    rw [eqn x hx,mul_div_cancel_left₀ _ (by linarith : x≠0)]
  apply (hD.congr_of_eventuallyEq he).congr_deriv
  simp [F,max_eq_left (by linarith : 0≤u),max_eq_left (by linarith : 0≤u-1),eqn u hu]
  field_simp
  <;> ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

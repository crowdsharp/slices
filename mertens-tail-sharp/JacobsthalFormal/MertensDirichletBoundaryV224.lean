import JacobsthalFormal.MertensDirichletEulerV224
import JacobsthalFormal.MertensHarmonicConvergenceV224
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-! Evaluation of the prime Dirichlet sum at the singular boundary s=1.
This fixes the constant for Dirichlet smoothing independently of the harmonic
limit C. Connecting this smoothed limit to C remains a separate Abelian step. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter Set
open scoped BigOperators Topology
noncomputable section

/-- The real zeta series with its simple pole removed tends to Euler's constant. -/
theorem mertensDirichletZeta_regularized_tendsto :
    Tendsto (fun s : ℝ => mertensDirichletZeta s-1/(s-1)) (𝓝[>] 1)
      (𝓝 Real.eulerMascheroniConstant) := by
  have ht := (ZetaAsymptotics.continuousOn_term_tsum.continuousWithinAt
    (show (1:ℝ) ∈ Ici 1 by simp)).mono Ioi_subset_Ici_self
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (hid.mul ht)
  have he : 1-1*ZetaAsymptotics.term_tsum 1 = Real.eulerMascheroniConstant := by
    have hsum := ZetaAsymptotics.term_tsum_one.tsum_eq
    change ZetaAsymptotics.term_tsum 1 = 1-Real.eulerMascheroniConstant at hsum
    rw [hsum]; ring
  rw [he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [mertensDirichletZeta_shift hs, ZetaAsymptotics.zeta_limit_aux1 hs]

/-- The residue is one, stated wholly in terms of the real convergent series. -/
theorem mertensDirichletZeta_residue_tendsto :
    Tendsto (fun s : ℝ => (s-1)*mertensDirichletZeta s) (𝓝[>] 1) (𝓝 1) := by
  have hid : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 0) := by
    have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.sub_const (1:ℝ)
  have h := (hid.mul mertensDirichletZeta_regularized_tendsto).add_const 1
  simp only [zero_mul, zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hn : s-1 ≠ 0 := by exact ne_of_gt (sub_pos.mpr hs)
  field_simp
  ring

/-- The logarithmic zeta singularity has zero constant term. -/
theorem mertensDirichletZeta_log_tendsto :
    Tendsto (fun s : ℝ => Real.log (mertensDirichletZeta s)+Real.log (s-1))
      (𝓝[>] 1) (𝓝 0) := by
  have h := (Real.continuousAt_log one_ne_zero).tendsto.comp
    mertensDirichletZeta_residue_tendsto
  simp only [Real.log_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  dsimp only [Function.comp_def]
  rw [Real.log_mul (ne_of_gt (sub_pos.mpr hs)) (mertensDirichletZeta_pos hs).ne']
  ring

/-- Independent evaluation of the constant in the prime Dirichlet asymptotic. -/
theorem mertensPrimeDirichlet_boundary :
    Tendsto (fun s : ℝ => mertensPrimeDirichletSum s+Real.log (s-1)) (𝓝[>] 1)
      (𝓝 (mertensPrimeConstant-Real.eulerMascheroniConstant)) := by
  have h := mertensDirichletZeta_log_tendsto.sub mertensDirichletCorrection_tsum_tendsto_one
  have he : (0:ℝ)-(Real.eulerMascheroniConstant-mertensPrimeConstant) =
      mertensPrimeConstant-Real.eulerMascheroniConstant := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [mertensDirichletZeta_log hs]
  ring

/-- Equivalent positive-parameter form, convenient for a Laplace/Abel argument. -/
theorem mertensPrimeDirichlet_boundary_zero :
    Tendsto (fun ε : ℝ => mertensPrimeDirichletSum (1+ε)+Real.log ε) (𝓝[>] 0)
      (𝓝 (mertensPrimeConstant-Real.eulerMascheroniConstant)) := by
  have ht : Tendsto (fun ε : ℝ => 1+ε) (𝓝[>] 0) (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hi.const_add (1:ℝ)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      change 1 < 1+ε
      change 0 < ε at hε
      linarith
  simpa only [Function.comp_def, add_sub_cancel_left] using mertensPrimeDirichlet_boundary.comp ht

/-- The exact remaining Abelian comparison, stated as an equivalence.
Neither side of this equivalence is asserted here. -/
theorem mertensPrimeDirichlet_harmonic_limit_iff :
    Tendsto (fun ε : ℝ => mertensPrimeDirichletSum (1+ε)+Real.log ε) (𝓝[>] 0)
      (𝓝 (mertensHarmonicLimit-Real.eulerMascheroniConstant)) ↔
        mertensHarmonicLimit = mertensPrimeConstant := by
  constructor
  · intro h
    have he := tendsto_nhds_unique h mertensPrimeDirichlet_boundary_zero
    linarith
  · intro h
    simpa only [h] using mertensPrimeDirichlet_boundary_zero

end
end JacobsthalFormal

import Pass90EmpiricalAbel

namespace TwinBrunSieve.Certificate90Fourier
open MeasureTheory Set Filter Topology
open scoped BigOperators

noncomputable def regularPhase (ω t : ℝ) : ℂ := Complex.exp ((t:ℂ)*((ω:ℂ)*Complex.I))
noncomputable def intervalPeak (x y ω : ℝ) : ℂ :=
  ((twinPrimeInterval x y).card:ℝ)⁻¹ • ∑ p ∈ twinPrimeInterval x y, regularPhase ω ((p-x)/y)
noncomputable def uniformPeak (ω : ℝ) : ℂ := ∫ t in Icc (0:ℝ) 1, regularPhase ω t

theorem phase_norm (ω t : ℝ) : ‖regularPhase ω t‖ = 1 := by
  simp [regularPhase,Complex.norm_exp,Complex.mul_re]

theorem actual_peak_error {x y : ℝ} (hy : 0<y) (hs : (twinPrimeInterval x y).Nonempty) (ω : ℝ) :
    ‖intervalPeak x y ω-uniformPeak ω‖ ≤ |ω| * twinDiscrepancy x y := by
  let g := fun t => regularPhase ω t*((ω:ℂ)*Complex.I)
  have hd (t : ℝ) : HasDerivAt (regularPhase ω) (g t) t := by
    simpa only [g,regularPhase,id_eq,Complex.ofReal_one,one_mul] using
      (((hasDerivAt_id t).ofReal_comp.mul_const ((ω:ℂ)*Complex.I)).cexp)
  have hc : Continuous g := by unfold g regularPhase; fun_prop
  have hz (p : ℕ) (hp : p∈twinPrimeInterval x y) : ((p:ℝ)-x)/y ∈ Icc (0:ℝ) 1 := by
    obtain ⟨_,_,hl,hu⟩ := mem_twinPrimeInterval.mp hp
    exact ⟨div_nonneg (sub_nonneg.mpr hl.le) hy.le, (div_le_one hy).mpr (by linarith)⟩
  have h := empirical_abel_identity (twinPrimeInterval x y) hs _ hz hd hc
  change intervalPeak x y ω-uniformPeak ω = ∫ t in Icc (0:ℝ) 1, (t-twinShare x y t) • g t at h
  rw [h]
  calc
    _ ≤ ∫ t in Icc (0:ℝ) 1, ‖(t-twinShare x y t) • g t‖ := norm_integral_le_integral_norm _
    _ = ∫ t in Icc (0:ℝ) 1, |ω| * |twinShare x y t-t| := by
      apply integral_congr_ae
      filter_upwards with t
      simp only [norm_smul,Real.norm_eq_abs,g,norm_mul,phase_norm,Complex.norm_real,Complex.norm_I,mul_one,one_mul]
      rw [abs_sub_comm t,mul_comm]
    _ = _ := by rw [integral_const_mul,integral_Icc_eq_integral_Ioo,twinDiscrepancy]

end TwinBrunSieve.Certificate90Fourier

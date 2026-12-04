import Pass90FareyEnergy
import TwinBrunSieve.BandlimitedKernel

namespace TwinBrunSieve.Certificate90Fourier
open MeasureTheory Set
local notation "𝕋" => AddCircle (1 : ℝ)
local notation "torusHaar" => AddCircle.haarAddCircle (T := 1)

/-- The actual Fourier energy inside one origin arc already pays the reciprocal majorant cost. -/
theorem arc_energy_of_majorant (s : Finset ℤ) (k : C(𝕋,ℂ)) (r c : ℝ) (hc : 0<c)
    (hs : ∀ x, x ∉ Metric.ball 0 r → k x=0)
    (hk : ∫ x, ‖k x‖^2 ∂torusHaar ≤ c)
    (hm : ∀ n∈s, 1≤(torusKernelSample k n).re) :
    (s.card:ℝ)^2 / c ≤ ∫ x in Metric.ball (0:𝕋) r, ‖sieveFourierPolynomial s (fun _ => 1) x‖^2 ∂torusHaar := by
  let B := Metric.ball (0:𝕋) r
  let P := sieveFourierPolynomial s (fun _ => 1)
  have hpk := torusKernelSample_majorizes_indicator k s hm
  change _ ≤ (inner (𝕜:=ℂ) (torusKernelLp k) (torusKernelLp P)).re at hpk
  rw [torusKernelLp_inner] at hpk
  have he : (∫ x in B, P x*starRingEnd ℂ (k x) ∂torusHaar) =
      (∫ x, P x*starRingEnd ℂ (k x) ∂torusHaar) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hs x hx])
  rw [← he] at hpk
  have hnorm := (hpk.trans (Complex.re_le_norm _)).trans (norm_integral_le_integral_norm _)
  simp only [norm_mul,RCLike.norm_conj] at hnorm
  have hcs := integral_mul_norm_le_Lp_mul_Lq (μ:=(torusHaar).restrict B)
    Real.HolderConjugate.two_two
    (P.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (k.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simp only [← Real.sqrt_eq_rpow,Real.rpow_two] at hcs
  have hle := hnorm.trans hcs
  have hi : 0 ≤ ∫ x in B, ‖P x‖^2 ∂torusHaar := integral_nonneg fun x => sq_nonneg _
  have hj : 0 ≤ ∫ x in B, ‖k x‖^2 ∂torusHaar := integral_nonneg fun x => sq_nonneg _
  have he' : (∫ x in B, ‖k x‖^2 ∂torusHaar) ≤ c :=
    (setIntegral_le_integral ((k.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (Filter.Eventually.of_forall fun x => sq_nonneg _)).trans hk
  apply (div_le_iff₀ hc).mpr
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg s.card) hle 2
  rw [mul_pow,Real.sq_sqrt hi,Real.sq_sqrt hj] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left he' hi)

end TwinBrunSieve.Certificate90Fourier

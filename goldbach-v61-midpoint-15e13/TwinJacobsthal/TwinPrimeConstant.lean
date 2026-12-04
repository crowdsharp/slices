import TwinJacobsthal.TwinConstantLocalFactors

open scoped BigOperators
open Filter Topology
namespace TwinJacobsthal
noncomputable section

/-- The standard twin-prime constant, indexed over primes with the factor at two omitted. -/
def twinPrimeConstant : ℝ := ∏' p : Nat.Primes, twinPrimeEulerFactor p

theorem gContourEulerFactor_hasProd : HasProd gContourEulerFactor (∑' n : ℕ, gContourCorrection n) :=
  gContourCorrection_rational_eulerProduct

theorem gContourKernelSum_one_le : 1≤∑' n : ℕ, gContourCorrection n := by
  apply ge_of_tendsto gContourEulerFactor_hasProd
  apply Filter.Eventually.of_forall
  intro s
  calc
    1 = ∏ p ∈ s, (1:ℝ) := by simp
    _ ≤ ∏ p ∈ s, gContourEulerFactor p :=
      Finset.prod_le_prod (by intros; norm_num) (fun p _ => gContourEulerFactor_one_le p)

theorem gContourKernelSum_pos : 0<∑' n : ℕ, gContourCorrection n :=
  lt_of_lt_of_le zero_lt_one gContourKernelSum_one_le

theorem gContourEulerFactor_inverse_hasProd :
    HasProd (fun p : Nat.Primes => (gContourEulerFactor p)⁻¹) (∑' n : ℕ, gContourCorrection n)⁻¹ := by
  have h := gContourEulerFactor_hasProd
  change Tendsto (fun s : Finset Nat.Primes => ∏ p ∈ s, gContourEulerFactor p) atTop _ at h
  simpa only [HasProd, Finset.prod_inv_distrib] using h.inv₀ gContourKernelSum_pos.ne'

theorem twinPrimeConstant_hasProd :
    HasProd twinPrimeEulerFactor ((3/4:ℝ)*(∑' n : ℕ, gContourCorrection n)⁻¹) := by
  let p3 : Nat.Primes := ⟨3, by decide⟩
  have hs : HasProd (fun p : Nat.Primes => if (p:ℕ)=3 then (3/4:ℝ) else 1) (3/4:ℝ) := by
    convert hasProd_ite_eq p3 (3/4:ℝ) using 1
    funext p
    have he : (p:ℕ)=3 ↔ p=p3 := by
      constructor
      · intro h; exact Subtype.ext h
      · intro h; exact congrArg Subtype.val h
    simp only [he]
  convert hs.mul gContourEulerFactor_inverse_hasProd using 1
  funext p
  exact twinPrimeEulerFactor_g_inverse p

theorem twinPrimeConstant_eq_kernelSum :
    twinPrimeConstant=(3/4:ℝ)/(∑' n : ℕ, gContourCorrection n) := by
  simpa only [twinPrimeConstant, div_eq_mul_inv] using twinPrimeConstant_hasProd.tprod_eq

theorem twinPrimeConstant_pos : 0<twinPrimeConstant := by
  rw [twinPrimeConstant_eq_kernelSum]
  exact div_pos (by norm_num) gContourKernelSum_pos

theorem twinPrimeConstant_le_three_quarters : twinPrimeConstant≤3/4 := by
  rw [twinPrimeConstant_eq_kernelSum]
  apply (div_le_iff₀ gContourKernelSum_pos).mpr
  nlinarith [gContourKernelSum_one_le]

theorem twinPrimeConstant_product_value : HasProd twinPrimeEulerFactor twinPrimeConstant := by
  rw [twinPrimeConstant_eq_kernelSum, div_eq_mul_inv]
  exact twinPrimeConstant_hasProd

/-- Exact identification of the leading G2 coefficient with the constant named in the paper. -/
theorem gContourLeadingCoefficient_twinPrimeConstant :
    gContourLeadingCoefficient=1/(24*twinPrimeConstant) := by
  rw [gContourLeadingCoefficient, kernelLogMoment_zero, twinPrimeConstant_eq_kernelSum]
  field_simp [gContourKernelSum_pos.ne']
  ring

theorem gContourLeadingCoefficient_pos : 0<gContourLeadingCoefficient := by
  rw [gContourLeadingCoefficient_twinPrimeConstant]
  exact div_pos (by norm_num) (mul_pos (by norm_num) twinPrimeConstant_pos)

end
end TwinJacobsthal

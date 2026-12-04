import TwinBrunSieve.KernelEulerZero

namespace TwinBrunSieve
open scoped BigOperators

/-- Standard twin factor, with the prime two omitted by assigning factor one. -/
noncomputable def twinEulerFactor (p : ℕ) : ℝ :=
  if p=2 then 1 else (p : ℝ)*((p : ℝ)-2)/((p : ℝ)-1)^2

/-- The manuscript's normalization C=2 times the product over odd primes. -/
noncomputable def twinConstant : ℝ := 2*∏' p : Nat.Primes, twinEulerFactor p

theorem twinEulerFactor_two : twinEulerFactor 2 = 1 := by norm_num [twinEulerFactor]

theorem twinEulerFactor_three : twinEulerFactor 3 = 3/4 := by norm_num [twinEulerFactor]

theorem twinEulerFactor_eq (p : Nat.Primes) :
    twinEulerFactor p = (if (p : ℕ)=3 then (3/4 : ℝ) else 1)*
      (largePrimeReciprocalFactor p)⁻¹ := by
  by_cases h2 : (p : ℕ)=2
  · simp [h2,twinEulerFactor,largePrimeReciprocalFactor]
  by_cases h3 : (p : ℕ)=3
  · norm_num [h3,twinEulerFactor,largePrimeReciprocalFactor]
  · simp [h2,h3,twinEulerFactor,largePrimeReciprocalFactor,inv_div]

/-- Convergence to a positive limit follows from the actual kernel product. -/
theorem twinEulerFactor_hasProd :
    HasProd (fun p : Nat.Primes => twinEulerFactor p) (1/(12*kernelMoment 0)) := by
  have h3 : HasProd (fun p : Nat.Primes => if (p : ℕ)=3 then (3/4 : ℝ) else 1) (3/4) := by
    simpa only [Subtype.ext_iff] using (hasProd_ite_eq (⟨3,Nat.prime_three⟩ : Nat.Primes) (3/4 : ℝ))
  have h := h3.mul largePrimeReciprocalFactor_inv_hasProd
  have he : (3/4 : ℝ)*(9*kernelMoment 0)⁻¹ = 1/(12*kernelMoment 0) := by ring
  simpa only [← twinEulerFactor_eq,he] using h

theorem twinEulerFactor_product_pos : 0 < ∏' p : Nat.Primes, twinEulerFactor p := by
  rw [twinEulerFactor_hasProd.tprod_eq]
  exact div_pos (by norm_num) (mul_pos (by norm_num) kernelMoment_zero_pos)

theorem twinConstant_pos : 0 < twinConstant :=
  mul_pos (by norm_num) twinEulerFactor_product_pos

theorem twinConstant_eq_moment_inverse : twinConstant = 1/(6*kernelMoment 0) := by
  rw [twinConstant,twinEulerFactor_hasProd.tprod_eq]
  ring

/-- The paper's G6(0)=1/(6C), proved without numeric assumptions. -/
theorem kernelMoment_zero_eq_twinConstant : kernelMoment 0 = 1/(6*twinConstant) := by
  rw [twinConstant_eq_moment_inverse]
  field_simp

theorem kernel_sum_eq_twinConstant :
    (∑' n : ℕ, (fiveRoughKernel n : ℝ)) = 1/(6*twinConstant) := by
  rw [← kernelMoment_zero]
  exact kernelMoment_zero_eq_twinConstant

theorem twinConstant_upper : twinConstant ≤ 3/2 := by
  rw [twinConstant_eq_moment_inverse]
  apply (div_le_iff₀ (mul_pos (by norm_num) kernelMoment_zero_pos)).mpr
  nlinarith [kernelMoment_zero_lower]

/-- Exact leading Laurent coefficient, with the manuscript's normalization. -/
theorem laurent_leading_coefficient : kernelMoment 0/2 = 1/(12*twinConstant) := by
  rw [kernelMoment_zero_eq_twinConstant]
  ring

theorem laurent_leading_coefficient_pos : 0 < kernelMoment 0/2 :=
  div_pos kernelMoment_zero_pos (by norm_num)

/-- Coefficient normalization with only the first two moment identities left
as hypotheses; the zero moment and twin constant have been established. -/
theorem kernelLaurentPolynomial_twin_normalized
    (b c S₁ S₂ t : ℝ)
    (h1 : kernelMoment 1 = -S₁*kernelMoment 0)
    (h2 : kernelMoment 2 = (S₁^2+S₂)*kernelMoment 0) :
    kernelLaurentPolynomial b c t = (1/(12*twinConstant))*
      (t^2+2*(S₁+b)*t+(S₁+b)^2+S₂-b^2+2*c) := by
  rw [kernelLaurentPolynomial_of_moment_identities b c (kernelMoment 0) S₁ S₂ t rfl h1 h2,
    laurent_leading_coefficient]

end TwinBrunSieve

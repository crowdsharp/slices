import TwinBrunSieve.KernelLaurent

namespace TwinBrunSieve
open scoped BigOperators

noncomputable def kernelEulerZero (p : ℕ) : ℝ :=
  1+(fiveRoughKernel p : ℝ)+(fiveRoughKernel (p^2) : ℝ)+(fiveRoughKernel (p^3) : ℝ)

/-- Reciprocal twin factors with the exceptional primes removed. -/
noncomputable def largePrimeReciprocalFactor (p : ℕ) : ℝ :=
  if p=2 ∨ p=3 then 1 else ((p : ℝ)-1)^2/((p : ℝ)*((p : ℝ)-2))

theorem kernelEulerZero_two : kernelEulerZero 2 = 1/4 := by
  rcases fiveRoughKernel_two_coefficients with ⟨h1,h2,h3⟩
  norm_num [kernelEulerZero,h1,h2,h3]

theorem kernelEulerZero_three : kernelEulerZero 3 = 4/9 := by
  rcases fiveRoughKernel_three_coefficients with ⟨h1,h2,h3⟩
  norm_num [kernelEulerZero,h1,h2,h3]

theorem kernelEulerZero_large_prime {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    kernelEulerZero p = ((p : ℝ)-1)^2/((p : ℝ)*((p : ℝ)-2)) := by
  rcases fiveRoughKernel_large_prime_coefficients hp h5 with ⟨h1,h2,h3⟩
  have e1 := congrArg (fun x : ℚ => (x : ℝ)) h1
  have e2 := congrArg (fun x : ℚ => (x : ℝ)) h2
  have e3 := congrArg (fun x : ℚ => (x : ℝ)) h3
  push_cast at e1 e2 e3
  unfold kernelEulerZero
  rw [e1,e2,e3]
  have hpr : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have h0 : (p : ℝ) ≠ 0 := by linarith
  have h2 : (p : ℝ)-2 ≠ 0 := by linarith
  field_simp
  ring

theorem kernelEulerZero_hasProd :
    HasProd (fun p : Nat.Primes => kernelEulerZero p) (kernelMoment 0) := by
  simpa only [kernelEulerZero,kernelSignedWeight,Real.rpow_zero,mul_one,kernelMoment_zero] using
    (kernelSignedWeight_eulerProduct (a:=0) (by norm_num))

theorem largePrimeReciprocalFactor_eq (p : Nat.Primes) :
    largePrimeReciprocalFactor p =
      ((if (p : ℕ)=2 then (4 : ℝ) else 1)*(if (p : ℕ)=3 then (9/4 : ℝ) else 1))*
        kernelEulerZero p := by
  by_cases h2 : (p : ℕ)=2
  · simp [largePrimeReciprocalFactor,h2,kernelEulerZero_two]
  by_cases h3 : (p : ℕ)=3
  · simp [largePrimeReciprocalFactor,h3,kernelEulerZero_three]
  have h5 : 5 ≤ (p : ℕ) := by
    have hp2 := p.property.two_le
    have ho := p.property.eq_two_or_odd.resolve_left h2
    omega
  simp [largePrimeReciprocalFactor,h2,h3,kernelEulerZero_large_prime p.property h5]

theorem largePrimeReciprocalFactor_hasProd :
    HasProd (fun p : Nat.Primes => largePrimeReciprocalFactor p) (9*kernelMoment 0) := by
  have h2 : HasProd (fun p : Nat.Primes => if (p : ℕ)=2 then (4 : ℝ) else 1) 4 := by
    simpa only [Subtype.ext_iff] using (hasProd_ite_eq (⟨2,Nat.prime_two⟩ : Nat.Primes) (4 : ℝ))
  have h3 : HasProd (fun p : Nat.Primes => if (p : ℕ)=3 then (9/4 : ℝ) else 1) (9/4) := by
    simpa only [Subtype.ext_iff] using (hasProd_ite_eq (⟨3,Nat.prime_three⟩ : Nat.Primes) (9/4 : ℝ))
  have h := (h2.mul h3).mul kernelEulerZero_hasProd
  simpa only [← largePrimeReciprocalFactor_eq,show (4 : ℝ)*(9/4)=9 by norm_num] using h

theorem largePrimeReciprocalFactor_ge_one (p : Nat.Primes) :
    1 ≤ largePrimeReciprocalFactor p := by
  by_cases h : (p : ℕ)=2 ∨ (p : ℕ)=3
  · simp [largePrimeReciprocalFactor,h]
  have h5 : 5 ≤ (p : ℕ) := by
    have hp2 := p.property.two_le
    have ho := p.property.eq_two_or_odd.resolve_left (fun h2 => h (Or.inl h2))
    omega
  have hpr : (5 : ℝ) ≤ (p : ℕ) := by exact_mod_cast h5
  rw [largePrimeReciprocalFactor,if_neg h]
  have hd : (0 : ℝ) < ((p : ℕ) : ℝ)*(((p : ℕ) : ℝ)-2) :=
    mul_pos (by linarith) (by linarith)
  apply (le_div_iff₀ hd).mpr
  nlinarith

theorem kernelMoment_zero_lower : (1/9 : ℝ) ≤ kernelMoment 0 := by
  have h : (1 : ℝ) ≤ 9*kernelMoment 0 := by
    apply le_hasProd_of_le_prod largePrimeReciprocalFactor_hasProd
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [Finset.prod_insert hp]
      have hf := largePrimeReciprocalFactor_ge_one p
      nlinarith [mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr ih)]
  linarith

theorem kernelMoment_zero_pos : 0 < kernelMoment 0 := by linarith [kernelMoment_zero_lower]

/-- Inversion uses the positive product limit, not only nonzero local factors. -/
theorem largePrimeReciprocalFactor_inv_hasProd :
    HasProd (fun p : Nat.Primes => (largePrimeReciprocalFactor p)⁻¹)
      (9*kernelMoment 0)⁻¹ := by
  have hn : 9*kernelMoment 0 ≠ 0 := ne_of_gt (mul_pos (by norm_num) kernelMoment_zero_pos)
  have h := largePrimeReciprocalFactor_hasProd.inv₀ hn
  simpa only [HasProd,Finset.prod_inv_distrib] using h

end TwinBrunSieve

import TwinBrunSieve.LogEulerAtom

namespace TwinBrunSieve
open Filter
open scoped Topology

noncomputable def kernelPrimeFactor (p : ℕ) (s : ℝ) : ℝ :=
  (1+(sieveLocal p : ℝ)*Real.exp (-Real.log (p : ℝ)*s))*
    (1-Real.exp (-Real.log (p : ℝ)*s)/(p : ℝ))^2
noncomputable def kernelPrimeLog (p : ℕ) (s : ℝ) : ℝ := Real.log (kernelPrimeFactor p s)
noncomputable def primeLogSlope (p : ℕ) : ℝ :=
  -Real.log (p : ℝ)*(sieveLocal p : ℝ)/(1+(sieveLocal p : ℝ))+
    2*Real.log (p : ℝ)/((p : ℝ)-1)
noncomputable def primeLogCurvature (p : ℕ) : ℝ :=
  (Real.log (p : ℝ))^2*(sieveLocal p : ℝ)/(1+(sieveLocal p : ℝ))^2-
    2*(p : ℝ)*(Real.log (p : ℝ))^2/((p : ℝ)-1)^2

theorem sieveLocal_nonneg (p : ℕ) (hp : p.Prime) : (0 : ℝ) ≤ (sieveLocal p : ℝ) := by
  by_cases h : p=2 ∨ p=3
  · simp [sieveLocal,h]
  have h5 : 5 ≤ p := by
    have h2 := hp.two_le
    have ho := hp.eq_two_or_odd.resolve_left (fun hh => h (Or.inl hh))
    omega
  have hq : (5 : ℚ) ≤ p := by exact_mod_cast h5
  have hs : (0 : ℚ) ≤ sieveLocal p := by
    simp only [sieveLocal,if_neg h]
    exact div_nonneg (by norm_num) (by linarith)
  exact_mod_cast hs

/-- The factor is precisely the degree-three polynomial of the actual kernel. -/
theorem kernelPrimeFactor_polynomial {p : ℕ} (hp : p.Prime) (s : ℝ) :
    kernelPrimeFactor p s = 1+(fiveRoughKernel p : ℝ)*Real.exp (-Real.log (p : ℝ)*s)+
      (fiveRoughKernel (p^2) : ℝ)*(Real.exp (-Real.log (p : ℝ)*s))^2+
      (fiveRoughKernel (p^3) : ℝ)*(Real.exp (-Real.log (p : ℝ)*s))^3 := by
  have h1 := congrArg (fun x : ℚ => (x : ℝ)) (fiveRoughKernel_prime_one hp)
  have h2 := congrArg (fun x : ℚ => (x : ℝ)) (fiveRoughKernel_prime_two hp)
  have h3 := congrArg (fun x : ℚ => (x : ℝ)) (fiveRoughKernel_prime_three hp)
  push_cast at h1 h2 h3
  rw [h1,h2,h3]
  unfold kernelPrimeFactor
  ring

theorem kernelPrimeLog_eventually_atoms {p : ℕ} (hp : p.Prime) :
    kernelPrimeLog p =ᶠ[𝓝 (0 : ℝ)]
      (fun s => logEulerAtom (sieveLocal p : ℝ) (Real.log (p : ℝ)) s+
        2*logEulerAtom (-(p : ℝ)⁻¹) (Real.log (p : ℝ)) s) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ha : 1+(sieveLocal p : ℝ) ≠ 0 := by linarith [sieveLocal_nonneg p hp]
  have hb : 1+(-(p : ℝ)⁻¹) ≠ 0 := by
    have hlt : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr (by linarith)
    linarith
  have hca := ((eulerAtom_inner_hasDerivAt (sieveLocal p : ℝ) (Real.log (p : ℝ)) 0).const_add 1).continuousAt
  have hcb := ((eulerAtom_inner_hasDerivAt (-(p : ℝ)⁻¹) (Real.log (p : ℝ)) 0).const_add 1).continuousAt
  have he1 := hca.eventually_ne (by simpa using ha)
  have he2 := hcb.eventually_ne (by simpa using hb)
  filter_upwards [he1,he2] with s hs1 hs2
  have he : 1-Real.exp (-Real.log (p : ℝ)*s)/(p : ℝ) =
      1+(-(p : ℝ)⁻¹)*Real.exp (-Real.log (p : ℝ)*s) := by ring
  unfold kernelPrimeLog kernelPrimeFactor
  rw [he,Real.log_mul hs1 (pow_ne_zero 2 hs2),Real.log_pow]
  simp [logEulerAtom]

theorem kernelPrimeLog_hasDerivAt_zero {p : ℕ} (hp : p.Prime) :
    HasDerivAt (kernelPrimeLog p) (primeLogSlope p) 0 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ha : 1+(sieveLocal p : ℝ) ≠ 0 := by linarith [sieveLocal_nonneg p hp]
  have hb : 1+(-(p : ℝ)⁻¹) ≠ 0 := by
    have hlt : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr (by linarith)
    linarith
  have h := ((logEulerAtom_hasDerivAt (sieveLocal p : ℝ) (Real.log (p : ℝ)) 0
    (by simpa using ha)).add ((logEulerAtom_hasDerivAt (-(p : ℝ)⁻¹) (Real.log (p : ℝ)) 0
    (by simpa using hb)).const_mul 2)).congr_of_eventuallyEq (kernelPrimeLog_eventually_atoms hp)
  convert h using 1
  simp only [logEulerAtomSlope,mul_zero,Real.exp_zero,mul_one]
  unfold primeLogSlope
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ)-1 ≠ 0 := by linarith
  have hd : 1+(-(p : ℝ)⁻¹)=((p : ℝ)-1)/(p : ℝ) := by field_simp; ring
  have hB : -Real.log (p : ℝ)*(-(p : ℝ)⁻¹)/(1+(-(p : ℝ)⁻¹)) =
      Real.log (p : ℝ)/((p : ℝ)-1) := by
    rw [hd]
    field_simp
  rw [hB]
  ring

theorem kernelPrimeLog_second_deriv_zero {p : ℕ} (hp : p.Prime) :
    deriv (deriv (kernelPrimeLog p)) 0 = primeLogCurvature p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ha : 1+(sieveLocal p : ℝ) ≠ 0 := by linarith [sieveLocal_nonneg p hp]
  have hb : 1+(-(p : ℝ)⁻¹) ≠ 0 := by
    have hlt : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr (by linarith)
    linarith
  have he : deriv (kernelPrimeLog p) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => logEulerAtomSlope (sieveLocal p : ℝ) (Real.log (p : ℝ)) s+
        2*logEulerAtomSlope (-(p : ℝ)⁻¹) (Real.log (p : ℝ)) s) := by
    have hc1 := ((eulerAtom_inner_hasDerivAt (sieveLocal p : ℝ) (Real.log (p : ℝ)) 0).const_add 1).continuousAt
    have hc2 := ((eulerAtom_inner_hasDerivAt (-(p : ℝ)⁻¹) (Real.log (p : ℝ)) 0).const_add 1).continuousAt
    filter_upwards [(kernelPrimeLog_eventually_atoms hp).deriv,
      hc1.eventually_ne (by simpa using ha),hc2.eventually_ne (by simpa using hb)] with s hs hsa hsb
    rw [hs]
    exact ((logEulerAtom_hasDerivAt _ _ s hsa).add ((logEulerAtom_hasDerivAt _ _ s hsb).const_mul 2)).deriv
  have h := ((logEulerAtomSlope_hasDerivAt (sieveLocal p : ℝ) (Real.log (p : ℝ)) 0
    (by simpa using ha)).add ((logEulerAtomSlope_hasDerivAt (-(p : ℝ)⁻¹) (Real.log (p : ℝ)) 0
    (by simpa using hb)).const_mul 2)).congr_of_eventuallyEq he
  rw [h.deriv]
  simp only [mul_zero,Real.exp_zero,mul_one]
  unfold primeLogCurvature
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ)-1 ≠ 0 := by linarith
  have hd : 1+(-(p : ℝ)⁻¹)=((p : ℝ)-1)/(p : ℝ) := by field_simp; ring
  have hB : (Real.log (p : ℝ))^2*(-(p : ℝ)⁻¹)/(1+(-(p : ℝ)⁻¹))^2 =
      -(p : ℝ)*(Real.log (p : ℝ))^2/((p : ℝ)-1)^2 := by
    rw [hd]
    field_simp
    ring
  rw [hB]
  ring

theorem primeLogSlope_two : primeLogSlope 2 = 2*Real.log 2 := by norm_num [primeLogSlope,sieveLocal]
theorem primeLogSlope_three : primeLogSlope 3 = Real.log 3 := by norm_num [primeLogSlope,sieveLocal]
theorem primeLogCurvature_two : primeLogCurvature 2 = -4*(Real.log 2)^2 := by norm_num [primeLogCurvature,sieveLocal]
theorem primeLogCurvature_three : primeLogCurvature 3 = -(3/2)*(Real.log 3)^2 := by norm_num [primeLogCurvature,sieveLocal]; ring

theorem primeLogSlope_large {p : ℕ} (h5 : 5 ≤ p) :
    primeLogSlope p = 2*Real.log (p : ℝ)/((p : ℝ)*((p : ℝ)-1)) := by
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have hl : (sieveLocal p : ℝ)=2/((p : ℝ)-2) := by
    simp [sieveLocal,show p≠2 by omega,show p≠3 by omega]
  unfold primeLogSlope
  rw [hl]
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ)-1 ≠ 0 := by linarith
  have hp2 : (p : ℝ)-2 ≠ 0 := by linarith
  field_simp
  ring

theorem primeLogCurvature_large {p : ℕ} (h5 : 5 ≤ p) :
    primeLogCurvature p = -2*(4*(p : ℝ)^2-5*(p : ℝ)+2)*(Real.log (p : ℝ))^2/
      ((p : ℝ)^2*((p : ℝ)-1)^2) := by
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have hl : (sieveLocal p : ℝ)=2/((p : ℝ)-2) := by
    simp [sieveLocal,show p≠2 by omega,show p≠3 by omega]
  unfold primeLogCurvature
  rw [hl]
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ)-1 ≠ 0 := by linarith
  have hp2 : (p : ℝ)-2 ≠ 0 := by linarith
  field_simp
  ring

end TwinBrunSieve

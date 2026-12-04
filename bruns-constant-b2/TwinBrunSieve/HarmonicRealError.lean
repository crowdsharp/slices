import TwinBrunSieve.GammaEnclosure
import TwinBrunSieve.DivisorHyperbola

/-! Uniform real-cutoff harmonic error bounds for the weighted hyperbola. -/
namespace TwinBrunSieve

noncomputable def harmonicLogError (x : ℝ) : ℝ :=
  (harmonic ⌊x⌋₊ : ℝ)-Real.log x-Real.eulerMascheroniConstant
noncomputable def harmonicUpperProfile (x : ℝ) : ℝ := Real.log x+1/(2*x)
noncomputable def harmonicLowerProfile (x : ℝ) : ℝ := Real.log x-1/(2*x)-1/(12*x^2)

theorem harmonic_integer_accelerated {n : ℕ} (hn : 1 ≤ n) :
    (1/2)*(n : ℝ)⁻¹-(1/12)*((n : ℝ)⁻¹)^2 ≤
      (harmonic n : ℝ)-Real.log n-Real.eulerMascheroniConstant ∧
    (harmonic n : ℝ)-Real.log n-Real.eulerMascheroniConstant ≤
      (1/2)*(n : ℝ)⁻¹-(1/12)*((n : ℝ)⁻¹)^2+(1/120)*((n : ℝ)⁻¹)^4 := by
  have h := gamma_accelerated_squeeze (n-1)
  have he : n-1+1=n := by omega
  rw [he] at h
  unfold gammaLower gammaUpper at h
  constructor <;> linarith

theorem harmonic_integer_upper {n : ℕ} (hn : 1 ≤ n) :
    (harmonic n : ℝ) ≤ Real.log n+Real.eulerMascheroniConstant+1/(2*(n : ℝ)) := by
  have h := (harmonic_integer_accelerated hn).2
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hi0 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have hi1 : (n : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr hnR
  have hp : ((n : ℝ)⁻¹)^4 ≤ ((n : ℝ)⁻¹)^2 := pow_le_pow_of_le_one hi0 hi1 (by decide)
  have he : 1/(2*(n : ℝ)) = (1/2)*(n : ℝ)⁻¹ := by simp [div_eq_mul_inv,mul_inv_rev]; ring
  rw [he]
  nlinarith [sq_nonneg ((n : ℝ)⁻¹)]

theorem harmonic_integer_lower_next (n : ℕ) :
    harmonicLowerProfile ((n : ℝ)+1)+Real.eulerMascheroniConstant ≤ (harmonic n : ℝ) := by
  have h := (harmonic_integer_accelerated (n:=n+1) (by omega)).1
  rw [harmonic_succ] at h
  push_cast at h
  unfold harmonicLowerProfile
  have he1 : 1/(2*((n : ℝ)+1)) = (1/2)*((n : ℝ)+1)⁻¹ := by
    simp [div_eq_mul_inv,mul_inv_rev]; ring
  have he2 : 1/(12*((n : ℝ)+1)^2) = (1/12)*(((n : ℝ)+1)⁻¹)^2 := by
    simp [div_eq_mul_inv,mul_inv_rev,inv_pow]; ring
  rw [he1,he2]
  linarith

theorem harmonicUpperProfile_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt harmonicUpperProfile ((2*x-1)/(2*x^2)) x := by
  have hi := hasDerivAt_id x
  have h := (Real.hasDerivAt_log hx.ne').add ((hi.inv hx.ne').const_mul (1/2))
  convert h using 1
  · funext y
    simp only [harmonicUpperProfile,one_div,mul_inv_rev,id_eq]
    ring
  · field_simp; ring

theorem harmonicLowerProfile_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt harmonicLowerProfile ((6*x^2+3*x+1)/(6*x^3)) x := by
  have hi := hasDerivAt_id x
  have h := ((Real.hasDerivAt_log hx.ne').sub ((hi.inv hx.ne').const_mul (1/2))).sub
    (((hi.inv hx.ne').pow 2).const_mul (1/12))
  convert h using 1
  · funext y
    simp only [harmonicLowerProfile,one_div,mul_inv_rev,inv_pow,id_eq]
    ring
  · field_simp; ring

theorem harmonicUpperProfile_monotone : MonotoneOn harmonicUpperProfile (Set.Ici 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · intro x hx
    change 1 ≤ x at hx
    exact (harmonicUpperProfile_deriv (by linarith : 0<x)).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 1 < x := by simpa using hx
    exact (harmonicUpperProfile_deriv (by linarith : 0<x)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 1 < x := by simpa using hx
    rw [(harmonicUpperProfile_deriv (by linarith : 0<x)).deriv]
    exact div_nonneg (by linarith) (by positivity)

theorem harmonicLowerProfile_monotone : MonotoneOn harmonicLowerProfile (Set.Ici 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · intro x hx
    change 1 ≤ x at hx
    exact (harmonicLowerProfile_deriv (by linarith : 0<x)).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 1 < x := by simpa using hx
    exact (harmonicLowerProfile_deriv (by linarith : 0<x)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 1 < x := by simpa using hx
    rw [(harmonicLowerProfile_deriv (by linarith : 0<x)).deriv]
    positivity

/-- The endpoint conventions are those of the actual floor harmonic sum. -/
theorem harmonicLogError_bounds {x : ℝ} (hx : 1 ≤ x) :
    -(1/(2*x)+1/(12*x^2)) ≤ harmonicLogError x ∧ harmonicLogError x ≤ 1/(2*x) := by
  have hx0 : 0 ≤ x := by linarith
  have hn : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by simpa using hx)
  have hnR : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hn
  have hupper := harmonicUpperProfile_monotone hnR hx (Nat.floor_le hx0)
  have hlower := harmonicLowerProfile_monotone hx
    (show 1 ≤ (⌊x⌋₊ : ℝ)+1 by linarith) (Nat.lt_floor_add_one x).le
  have hiU := harmonic_integer_upper hn
  have hiL := harmonic_integer_lower_next ⌊x⌋₊
  unfold harmonicUpperProfile at hupper
  unfold harmonicLowerProfile at hlower hiL
  unfold harmonicLogError
  constructor <;> linarith

theorem harmonicLogError_abs {x : ℝ} (hx : 1 ≤ x) :
    |harmonicLogError x| ≤ 1/(2*x)+1/(12*x^2) := by
  have h := harmonicLogError_bounds hx
  have hpos : 0 ≤ 1/(12*x^2) := by positivity
  exact abs_le.mpr ⟨h.1,by linarith⟩

end TwinBrunSieve

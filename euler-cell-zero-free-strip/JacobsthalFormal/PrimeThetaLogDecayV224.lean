import JacobsthalFormal.MangoldtPrimeTransferV224

/-! A fixed, explicit inverse-cubic logarithmic majorant of the actual
prime-only error. Its purpose is absolute integration of the weighted tail;
its coarse coefficient does not assert the paper's sharp numerical bounds. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter
open scoped Topology
noncomputable section

def mangoldtLogDecayConstant : ℝ :=
  (1+Real.log 4)^2*smoothedMangoldtDecayCoefficient*
    (Nat.factorial 16:ℝ)*(4000*zetaContourLinearConstant)^16

def primeThetaLogDecayConstant : ℝ :=
  5*Real.sqrt mangoldtLogDecayConstant+9*mangoldtLogDecayConstant+1280

theorem mangoldtLogDecayConstant_pos : 0 < mangoldtLogDecayConstant := by
  have := smoothedMangoldtDecayCoefficient_pos
  have := zetaContourLinearConstant_ge_one
  have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  unfold mangoldtLogDecayConstant
  positivity

private theorem scaled_exp_power_bound {u k : ℝ} (hu : 0 ≤ u) (hk : 0 < k)
    (n : ℕ) : u^n*Real.exp (-u/k) ≤ (Nat.factorial n:ℝ)*k^n := by
  have hf : (0:ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have h := Real.pow_div_factorial_le_exp (u/k) (div_nonneg hu hk.le) n
  have h1 : u^n ≤ ((Nat.factorial n:ℝ)*k^n)*Real.exp (u/k) := by
    have h2 := (div_le_iff₀ hf).mp h
    rw [div_pow] at h2
    have h3 := (div_le_iff₀ (pow_pos hk n)).mp h2
    nlinarith only [h3]
  have h4 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u/k)).le
  have he : Real.exp (u/k)*Real.exp (-u/k) = 1 := by
    rw [← Real.exp_add]
    rw [show u/k + -u/k = 0 by ring, Real.exp_zero]
  calc
    _ ≤ ((Nat.factorial n:ℝ)*k^n)*Real.exp (u/k)*Real.exp (-u/k) := h4
    _ = _ := by rw [mul_assoc, he, mul_one]

/-- The local envelope is integrably small after taking its square root. -/
theorem mangoldtLocalEnvelope_log_six_bound {x : ℝ} (hx : 2*Real.exp 1 ≤ x) :
    mangoldtLocalEnvelope x*(Real.log (x/2))^6 ≤ mangoldtLogDecayConstant := by
  have hl : 1 ≤ Real.log (x/2) := by
    have h : Real.exp 1 ≤ x/2 := by linarith
    simpa using Real.log_le_log (Real.exp_pos 1) h
  have hk : 0 < 4000*zetaContourLinearConstant := by
    have := zetaContourLinearConstant_ge_one
    positivity
  have hpow := scaled_exp_power_bound (Real.sqrt_nonneg (Real.log (x/2))) hk 16
  have hs : (Real.sqrt (Real.log (x/2)))^16 = (Real.log (x/2))^8 := by
    rw [show 16 = 2*8 by norm_num, pow_mul, Real.sq_sqrt (by linarith)]
  rw [hs] at hpow
  have henv := mul_le_mul_of_nonneg_right (mangoldtLocalEnvelope_le_scaled_decay hx)
    (pow_nonneg (by linarith : 0 ≤ Real.log (x/2)) 6)
  have hc : 0 ≤ (1+Real.log 4)^2*smoothedMangoldtDecayCoefficient :=
    mul_nonneg (sq_nonneg _) smoothedMangoldtDecayCoefficient_pos.le
  have hb := mul_le_mul_of_nonneg_left hpow hc
  calc
    _ ≤ (1+Real.log 4)^2*smoothedMangoldtDecayBound (x/2)*(Real.log (x/2))^6 := henv
    _ = ((1+Real.log 4)^2*smoothedMangoldtDecayCoefficient)*
        ((Real.log (x/2))^8*Real.exp (-Real.sqrt (Real.log (x/2))/(4000*zetaContourLinearConstant))) := by
      unfold smoothedMangoldtDecayBound
      ring
    _ ≤ mangoldtLogDecayConstant := by simpa only [mangoldtLogDecayConstant, mul_assoc] using hb

theorem mangoldtExplicitError_log_cube_bound {x : ℝ} (hx : 2*Real.exp 1 ≤ x) :
    mangoldtExplicitError x ≤
      (5*Real.sqrt mangoldtLogDecayConstant+9*mangoldtLogDecayConstant)/(Real.log (x/2))^3 := by
  have hl : 1 ≤ Real.log (x/2) := by
    have h : Real.exp 1 ≤ x/2 := by linarith
    simpa using Real.log_le_log (Real.exp_pos 1) h
  have hl0 : 0 < Real.log (x/2) := by linarith
  have hL : 1 ≤ (Real.log (x/2))^3 := one_le_pow₀ hl
  have hu := mangoldtLocalEnvelope_nonneg x
  have hb := mangoldtLocalEnvelope_log_six_bound hx
  have hs : Real.sqrt (mangoldtLocalEnvelope x)*(Real.log (x/2))^3 ≤
      Real.sqrt mangoldtLogDecayConstant := by
    apply Real.le_sqrt_of_sq_le
    calc
      _ = mangoldtLocalEnvelope x*(Real.log (x/2))^6 := by
        rw [mul_pow, Real.sq_sqrt hu]
        ring
      _ ≤ _ := hb
  have hh : (Real.log (x/2))^3 ≤ (Real.log (x/2))^6 := by
    nlinarith only [hL, sq_nonneg ((Real.log (x/2))^3-1)]
  have hu3 := (mul_le_mul_of_nonneg_left hh hu).trans hb
  apply (le_div_iff₀ (pow_pos hl0 3)).mpr
  unfold mangoldtExplicitError
  nlinarith only [hs, hu3]

/-- A concrete logarithmic majorant for the higher-prime-power correction. -/
theorem primePowerCorrection_log_cube_bound {x : ℝ} (hx : 2*Real.exp 1 ≤ x) :
    (Real.sqrt x/3+3)*Real.log x/x ≤ 1280/(Real.log (x/2))^3 := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hs1 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx1.le
  have hl : 0 < Real.log x := Real.log_pos hx1
  have hl2 : 0 < Real.log (x/2) := Real.log_pos (by
    have he' : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith)
  have hll : Real.log (x/2) ≤ Real.log x :=
    Real.log_le_log (by linarith) (by linarith)
  have hp := Real.pow_div_factorial_le_exp (Real.log x/2) (show 0 ≤ Real.log x/2 by positivity) 4
  rw [Real.exp_half, Real.exp_log hx0] at hp
  norm_num [Nat.factorial] at hp
  have hp' : (Real.log x)^4 ≤ 384*Real.sqrt x := by nlinarith only [hp]
  have hdiv : Real.log x/Real.sqrt x ≤ 384/(Real.log x)^3 := by
    apply (div_le_div_iff₀ hs (pow_pos hl 3)).mpr
    nlinarith only [hp']
  have hsmall : (Real.sqrt x/3+3)/Real.sqrt x ≤ 10/3 := by
    apply (div_le_iff₀ hs).mpr
    linarith
  have hlog : 0 ≤ Real.log x/Real.sqrt x := by positivity
  calc
    _ = ((Real.sqrt x/3+3)/Real.sqrt x)*(Real.log x/Real.sqrt x) := by
      rw [div_mul_div_comm, ← sq, Real.sq_sqrt hx0.le]
    _ ≤ (10/3)*(Real.log x/Real.sqrt x) := mul_le_mul_of_nonneg_right hsmall hlog
    _ ≤ (10/3)*(384/(Real.log x)^3) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ = 1280/(Real.log x)^3 := by ring
    _ ≤ 1280/(Real.log (x/2))^3 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hl2 3)
        (pow_le_pow_left₀ hl2.le hll 3)

theorem primeThetaLogDecayConstant_pos : 0 < primeThetaLogDecayConstant := by
  have := mangoldtLogDecayConstant_pos
  unfold primeThetaLogDecayConstant
  positivity

/-- An unconditional integrable-strength bound for the actual prime sum. -/
theorem primeThetaSummatory_log_cube_decay {x : ℝ} (hx : 2*Real.exp 1 ≤ x) :
    |primeThetaSummatory x/x-1| ≤ primeThetaLogDecayConstant/(Real.log (x/2))^3 := by
  have h := add_le_add (mangoldtExplicitError_log_cube_bound hx)
    (primePowerCorrection_log_cube_bound hx)
  exact (primeThetaSummatory_explicit_decay hx).trans (h.trans_eq (by
    unfold primeThetaLogDecayConstant
    ring))

end
end JacobsthalFormal

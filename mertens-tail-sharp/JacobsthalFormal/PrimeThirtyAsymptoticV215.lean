import JacobsthalFormal.PrimeThirtyIdentityV215
import JacobsthalFormal.PrimeFactorialRealV215
import JacobsthalFormal.PrimePowerUpperLogsV215
set_option autoImplicit false
namespace JacobsthalFormal
noncomputable section

def primeThirtyConstant : ℝ := Real.log 2/2+Real.log 3/3+Real.log 5/5-Real.log 30/30

theorem primeThirty_log30 : Real.log 30=Real.log 2+Real.log 3+Real.log 5 := by
  rw [show (30:ℝ)=2*3*5 by norm_num,Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)]

theorem primeThirtyConstant_bounds : (92/100:ℝ)≤primeThirtyConstant ∧ primeThirtyConstant≤921293/1000000 := by
  unfold primeThirtyConstant
  rw [primeThirty_log30]
  have h2 := primePowerUpperLog2_bounds
  have h3 := primePowerUpperLog3_bounds
  have h5 := primePowerUpperLog5_bounds
  constructor <;> linarith

theorem primeThirty_main_identity {x : ℝ} (hx : 0<x) :
    factorialMain x+factorialMain (x/30)-factorialMain (x/2)-factorialMain (x/3)-factorialMain (x/5)=
      primeThirtyConstant*x := by
  unfold factorialMain primeThirtyConstant
  rw [Real.log_div hx.ne' (by norm_num : (30:ℝ)≠0),
    Real.log_div hx.ne' (by norm_num : (2:ℝ)≠0),
    Real.log_div hx.ne' (by norm_num : (3:ℝ)≠0),
    Real.log_div hx.ne' (by norm_num : (5:ℝ)≠0)]
  ring

/-- Explicit linear main term, with only a logarithmic error. -/
theorem primeThirtyFactorial_bounds {n : ℕ} (hn : 30≤n) :
    primeThirtyConstant*n-1-5*Real.log (n:ℝ)≤primeThirtyFactorial n ∧
    primeThirtyFactorial n≤primeThirtyConstant*n-1+5*Real.log (n:ℝ) := by
  have h1 := log_factorial_div_bounds (n := n) (k := 1) (by decide) (by omega)
  have h2 := log_factorial_div_bounds (n := n) (k := 2) (by decide) (by omega)
  have h3 := log_factorial_div_bounds (n := n) (k := 3) (by decide) (by omega)
  have h5 := log_factorial_div_bounds (n := n) (k := 5) (by decide) (by omega)
  have h30 := log_factorial_div_bounds (n := n) (k := 30) (by decide) hn
  simp only [Nat.div_one,Nat.cast_one,div_one] at h1
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hlog (k : ℝ) (hk : 1≤k) : Real.log ((n:ℝ)/k)≤Real.log (n:ℝ) := by
    apply Real.log_le_log (div_pos hn0 (by linarith))
    exact (div_le_self hn0.le hk)
  have l2 := hlog 2 (by norm_num)
  have l3 := hlog 3 (by norm_num)
  have l5 := hlog 5 (by norm_num)
  have l30 := hlog 30 (by norm_num)
  have he := primeThirty_main_identity hn0
  unfold primeThirtyFactorial
  constructor <;> norm_cast at h1 h2 h3 h5 h30 <;> linarith

theorem primePsiNat_thirty_lower {n : ℕ} (hn : 30≤n) :
    primeThirtyConstant*n-1-5*Real.log (n:ℝ)≤primePsiNat n :=
  (primeThirtyFactorial_bounds hn).1.trans (primeThirtyFactorial_le_psi n)

end
end JacobsthalFormal

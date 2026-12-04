import TwinJacobsthal.ContourPolynomialLimits

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

def twinLocalFactor (x : ℝ) : ℝ := 1-1/(x-1)^2
def gContourEulerFactor (p : Nat.Primes) : ℝ :=
  if 5≤(p:ℕ) then ((p:ℝ)-1)^2/((p:ℝ)*((p:ℝ)-2)) else 1
def twinPrimeEulerFactor (p : Nat.Primes) : ℝ :=
  if 3≤(p:ℕ) then twinLocalFactor (p:ℝ) else 1

theorem twinLocalFactor_eq_ratio {x : ℝ} (hx : x≠1) :
    twinLocalFactor x=x*(x-2)/(x-1)^2 := by
  unfold twinLocalFactor
  field_simp [sub_ne_zero.mpr hx]
  ring

theorem twinLocalFactor_pos {x : ℝ} (hx : 3≤x) : 0<twinLocalFactor x := by
  rw [twinLocalFactor_eq_ratio (by linarith)]
  have hx0 : 0<x := by linarith
  have hx2 : 0<x-2 := by linarith
  have hx1 : 0<x-1 := by linarith
  exact div_pos (mul_pos hx0 hx2) (sq_pos_of_pos hx1)

theorem twinLocalFactor_le_one (x : ℝ) : twinLocalFactor x≤1 := by
  unfold twinLocalFactor
  have h : 0≤1/(x-1)^2 := by positivity
  linarith

theorem twinLocalFactor_three : twinLocalFactor 3=3/4 := by norm_num [twinLocalFactor]

theorem gContourEulerFactor_one_le (p : Nat.Primes) : 1≤gContourEulerFactor p := by
  unfold gContourEulerFactor
  split_ifs with hp
  · have h : (5:ℝ)≤p := by exact_mod_cast hp
    have hp0 : (0:ℝ)<p := by linarith
    have hp2 : 0<(p:ℝ)-2 := by linarith
    have hd : 0<(p:ℝ)*((p:ℝ)-2) := mul_pos hp0 hp2
    apply (one_le_div hd).mpr
    nlinarith
  · rfl

theorem twinPrimeEulerFactor_pos (p : Nat.Primes) : 0<twinPrimeEulerFactor p := by
  unfold twinPrimeEulerFactor
  split_ifs with hp
  · exact twinLocalFactor_pos (by exact_mod_cast hp)
  · norm_num

theorem twinPrimeEulerFactor_le_one (p : Nat.Primes) : twinPrimeEulerFactor p≤1 := by
  unfold twinPrimeEulerFactor
  split_ifs <;> first | exact twinLocalFactor_le_one _ | rfl

/-- The prime three supplies the missing factor between the G Euler product and the twin product. -/
theorem twinPrimeEulerFactor_g_inverse (p : Nat.Primes) :
    twinPrimeEulerFactor p=(if (p:ℕ)=3 then (3/4:ℝ) else 1)*(gContourEulerFactor p)⁻¹ := by
  by_cases h5 : 5≤(p:ℕ)
  · have h : (5:ℝ)≤p := by exact_mod_cast h5
    have hp3 : (p:ℕ)≠3 := by omega
    simp only [twinPrimeEulerFactor, if_pos (show 3≤(p:ℕ) by omega),
      gContourEulerFactor, if_pos h5, if_neg hp3, one_mul, inv_div]
    exact twinLocalFactor_eq_ratio (by linarith)
  · rcases prime_lt_five_cases p.property h5 with h2 | h3
    · simp [twinPrimeEulerFactor, gContourEulerFactor, h2]
    · simp [twinPrimeEulerFactor, gContourEulerFactor, h3, twinLocalFactor_three]

end
end TwinJacobsthal

import Pass70Prefix
import Pass71Fixed

namespace TwinBrunSieve.Certificate72
open Certificate71
attribute [local irreducible] bits exponent series logLo logHi
set_option maxRecDepth 1500

theorem floor_fraction {a b : ℕ} (hb : 0 < b) :
    ((a/b : ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b+1 : ℕ):ℝ) := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hb').mpr
    exact_mod_cast Nat.div_mul_le_self a b
  · apply (div_le_iff₀ hb').mpr
    exact_mod_cast (show a ≤ (a/b+1)*b by simpa [Nat.mul_comm] using (Nat.lt_mul_div_succ a hb).le)

noncomputable def slope (p : Nat) (z : ℝ) : ℝ := 2*z/((p:ℝ)*(p-1))
noncomputable def curvature (p : Nat) (z : ℝ) : ℝ :=
  2*(4*(p:ℝ)^2-5*p+2)*z^2/((p:ℝ)^2*((p:ℝ)-1)^2)

theorem slope_bounds {p : ℕ} (hp : 5 ≤ p) {z : ℝ}
    (hlog : (logLo p:ℝ)/1000000000000 ≤ z ∧ z ≤ (logHi p:ℝ)/1000000000000) :
    (lowerSlope p:ℝ)/10^15 ≤ slope p z ∧
      slope p z ≤ (upperSlope p:ℝ)/10^15 := by
  have hd : 0 < p*(p-1) := Nat.mul_pos (by omega) (by omega)
  have h := floor_fraction (a:=2*logLo p*1000) hd
  have h' := floor_fraction (a:=2*logHi p*1000) hd
  have hcast : ((p-1:ℕ):ℝ)=(p:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
  unfold slope
  have hden : 0 < (p:ℝ)*(p-1) := by simpa only [Nat.cast_mul,hcast] using (Nat.cast_pos.mpr hd : (0:ℝ)<(p*(p-1):ℕ))
  have hl := h.1
  have hu := h'.2
  change _ ≤ (upperSlope p:ℝ) at hu
  change (lowerSlope p:ℝ) ≤ _ at hl
  push_cast [hcast] at hl hu
  constructor
  · apply (div_le_div_iff₀ (by norm_num) hden).mpr
    have h1 := (le_div_iff₀ hden).mp hl
    linarith only [h1,hlog.1]
  · apply (div_le_div_iff₀ hden (by norm_num)).mpr
    have h1 := (div_le_iff₀ hden).mp hu
    linarith only [h1,hlog.2]

theorem curve_bounds {p : ℕ} (hp : 5 ≤ p) {z : ℝ}
    (hlog : (logLo p:ℝ)/1000000000000 ≤ z ∧ z ≤ (logHi p:ℝ)/1000000000000) :
    (lowerCurve p:ℝ)/10^15 ≤ curvature p z ∧
      curvature p z ≤ (upperCurve p:ℝ)/10^15 := by
  have hd : 0 < p^2*(p-1)^2*1000000000 := by
    have h1 : 0<p-1 := by omega
    have h2 : 0<p := by omega
    positivity
  have hcast : ((p-1:ℕ):ℝ)=(p:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hnat : 5*p ≤ 4*p^2+2 := by nlinarith
  have hcf : 0 ≤ 2*(4*(p:ℝ)^2+2-5*p) := by nlinarith
  have hden : 0 < (p:ℝ)^2*((p:ℝ)-1)^2 := by
    have hpos : 0<(p:ℝ)-1 := by linarith
    positivity
  have hl := (floor_fraction (a:=2*(4*p^2+2-5*p)*(logLo p)^2) hd).1
  have hu := (floor_fraction (a:=2*(4*p^2+2-5*p)*(logHi p)^2) hd).2
  change (lowerCurve p:ℝ) ≤ _ at hl
  change _ ≤ (upperCurve p:ℝ) at hu
  push_cast [hcast,Nat.cast_sub hnat] at hl hu
  have hL := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg (logLo p)) (by norm_num : (0:ℝ) ≤ 1000000000000)) hlog.1 2) hcf
  have hU := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((div_nonneg (Nat.cast_nonneg (logLo p)) (by norm_num : (0:ℝ) ≤ 1000000000000)).trans hlog.1) hlog.2 2) hcf
  unfold curvature
  constructor
  · apply (div_le_div_iff₀ (by norm_num) hden).mpr
    have h1 := (le_div_iff₀ (mul_pos hden (by norm_num))).mp hl
    linarith only [hL,h1]
  · apply (div_le_div_iff₀ hden (by norm_num)).mpr
    have h1 := (div_le_iff₀ (mul_pos hden (by norm_num))).mp hu
    linarith only [hU,h1]

end TwinBrunSieve.Certificate72

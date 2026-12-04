import Goldbach.HundredBTargets

/-! Functional model of IVal.sqrt, with exact integer floor and upward repair. -/
set_option Elab.async false
namespace Goldbach
namespace FixedPoint

def floorSqrt (n : ℤ) : ℤ := Nat.sqrt n.toNat
def ceilSqrt (n : ℤ) : ℤ := let k := floorSqrt n; if k*k < n then k+1 else k

theorem floorSqrt_nonneg (n : ℤ) : 0 ≤ floorSqrt n := by
  change (0 : ℤ) ≤ (Nat.sqrt n.toNat : ℤ)
  exact_mod_cast Nat.zero_le (Nat.sqrt n.toNat)

theorem floorSqrt_sq_le {n : ℤ} (hn : 0 ≤ n) : floorSqrt n*floorSqrt n ≤ n := by
  have h := Nat.sqrt_le n.toNat
  have hc : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
  exact_mod_cast (show (Nat.sqrt n.toNat : ℤ)*(Nat.sqrt n.toNat : ℤ) ≤ n by
    rw [← hc]
    exact_mod_cast h)

theorem lt_floorSqrt_succ_sq {n : ℤ} (hn : 0 ≤ n) : n < (floorSqrt n+1)*(floorSqrt n+1) := by
  have h := Nat.lt_succ_sqrt n.toNat
  have hc : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
  have ht : (n.toNat : ℤ) < ((Nat.sqrt n.toNat : ℤ)+1)*((Nat.sqrt n.toNat : ℤ)+1) := by
    exact_mod_cast h
  simpa only [hc,floorSqrt] using ht

theorem floorSqrt_eq_of_bounds {n k : ℤ} (hn : 0 ≤ n) (hk : 0 ≤ k)
    (hl : k*k ≤ n) (hu : n < (k+1)*(k+1)) : floorSqrt n = k := by
  have hf := floorSqrt_nonneg n
  have hlo := floorSqrt_sq_le hn
  have hhi := lt_floorSqrt_succ_sq hn
  apply le_antisymm
  · by_contra h
    have h : k+1 ≤ floorSqrt n := by omega
    nlinarith
  · by_contra h
    have h : floorSqrt n+1 ≤ k := by omega
    nlinarith

theorem ceilSqrt_nonneg (n : ℤ) : 0 ≤ ceilSqrt n := by
  have h := floorSqrt_nonneg n
  dsimp only [ceilSqrt]
  split_ifs <;> omega

theorem le_ceilSqrt_sq {n : ℤ} (hn : 0 ≤ n) : n ≤ ceilSqrt n*ceilSqrt n := by
  dsimp only [ceilSqrt]
  split_ifs with h
  · exact (lt_floorSqrt_succ_sq hn).le
  · omega

def sqrtInterval (s : ℤ) (I : Interval) : Interval :=
  ⟨floorSqrt (I.lo*s),ceilSqrt (I.hi*s)⟩

theorem sqrtInterval_sound {s : ℤ} (hs : 0 < s) {I : Interval} {x : ℝ}
    (hl : 0 ≤ I.lo) (hx : Contains s I x) :
    Contains s (sqrtInterval s I) (Real.sqrt x) := by
  have ho := contains_ordered hx
  have hhi : 0 ≤ I.hi := hl.trans ho
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hlR : (0 : ℝ) ≤ I.lo := by exact_mod_cast hl
  have hx0 : 0 ≤ x := by nlinarith [hx.1]
  have hlow : ((floorSqrt (I.lo*s) : ℤ) : ℝ)*floorSqrt (I.lo*s) ≤ (I.lo : ℝ)*s := by
    exact_mod_cast floorSqrt_sq_le (mul_nonneg hl hs.le)
  have hupp : (I.hi : ℝ)*s ≤ ((ceilSqrt (I.hi*s) : ℤ) : ℝ)*ceilSqrt (I.hi*s) := by
    exact_mod_cast le_ceilSqrt_sq (mul_nonneg hhi hs.le)
  have hlow0 : (0 : ℝ) ≤ floorSqrt (I.lo*s) := by exact_mod_cast floorSqrt_nonneg (I.lo*s)
  have hupp0 : (0 : ℝ) ≤ ceilSqrt (I.hi*s) := by exact_mod_cast ceilSqrt_nonneg (I.hi*s)
  have hroot := Real.sqrt_nonneg x
  have hsq : ((s : ℝ)*Real.sqrt x)^2 = (s : ℝ)*x*s := by
    rw [mul_pow,Real.sq_sqrt hx0]
    ring
  have hleft := mul_le_mul_of_nonneg_right hx.1 hsR.le
  have hright := mul_le_mul_of_nonneg_right hx.2 hsR.le
  have hmul : 0 ≤ (s : ℝ)*Real.sqrt x := mul_nonneg hsR.le hroot
  constructor
  · change (floorSqrt (I.lo*s) : ℝ) ≤ (s : ℝ)*Real.sqrt x
    nlinarith [sq_nonneg ((s : ℝ)*Real.sqrt x-floorSqrt (I.lo*s))]
  · change (s : ℝ)*Real.sqrt x ≤ (ceilSqrt (I.hi*s) : ℝ)
    nlinarith [sq_nonneg ((s : ℝ)*Real.sqrt x-ceilSqrt (I.hi*s))]

end FixedPoint
end Goldbach

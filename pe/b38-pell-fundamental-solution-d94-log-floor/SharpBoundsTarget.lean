import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Logarithmic Fundamental-Solution Floor log(x₁) ≥ C for Pell's Equation x² − 94y² = 1 (`forall x, y >= 1, x^2 - 94 * y^2 = 1 -> log(x) >= C  (log 2143295 = 14.577855...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ x ^ 2 = 94 * y ^ 2 + 1 → C ≤ Real.log (x : ℝ)

end SharpBounds

namespace SharpBounds
private theorem six_dvd (x y : ℕ) (h : x^2 = 94*y^2+1) : 6 ∣ y := by
  have h3 : y % 3 = 0 := by
    have hh := congrArg (fun n : ℕ => n%3) h
    change x^2%3 = (94*y^2+1)%3 at hh
    rw [Nat.add_mod, Nat.mul_mod 94 (y^2) 3, Nat.pow_mod x 2 3, Nat.pow_mod y 2 3] at hh
    have hx := Nat.mod_lt x (by decide : 0 < 3)
    have hy := Nat.mod_lt y (by decide : 0 < 3)
    interval_cases (x % 3) <;> interval_cases (y % 3) <;> norm_num at *
  have h8 : y % 2 = 0 := by
    have hh := congrArg (fun n : ℕ => n%8) h
    change x^2%8 = (94*y^2+1)%8 at hh
    rw [Nat.add_mod, Nat.mul_mod 94 (y^2) 8, Nat.pow_mod x 2 8, Nat.pow_mod y 2 8] at hh
    have hx := Nat.mod_lt x (by decide : 0 < 8)
    have hy := Nat.mod_lt y (by decide : 0 < 8)
    have hy' : (y % 8) % 2 = y % 2 := by omega
    rw [← hy']
    interval_cases (x % 8) <;> interval_cases (y % 8) <;> norm_num at *
  omega

/-- Checking y = 6, 12, …, 108 suffices after taking the complementary unit. -/
private theorem checkedSmall : ∀ i : Fin 18,
    (Nat.sqrt (94 * (6 * (1 + i.val)) ^ 2 + 1)) ^ 2 ≠
      94 * (6 * (1 + i.val)) ^ 2 + 1 := by
  decide +kernel

private theorem noSmallPell (x y : ℕ) (hy : 0 < y) (hsmall : y < 111)
    (he : x ^ 2 = 94 * y ^ 2 + 1) : False := by
  obtain ⟨k, hk⟩ := six_dvd x y he
  have hklt : k - 1 < 18 := by omega
  have hkadd : 1 + (k - 1) = k := by omega
  have h := checkedSmall ⟨k - 1, hklt⟩
  change (Nat.sqrt (94 * (6 * (1 + (k - 1))) ^ 2 + 1)) ^ 2 ≠ _ at h
  exact h (by rw [hkadd, ← hk, ← he, Nat.sqrt_eq'])

private theorem nine_mul_le_of_pell {x y : ℤ} (hx : 0 ≤ x)
    (he : x ^ 2 = 94 * y ^ 2 + 1) : 9 * y ≤ x :=
  le_of_sq_le_sq (by nlinarith only [he, sq_nonneg y]) hx

/-- Multiplying the inverse of a putative smaller unit by the exhibited unit
produces another positive solution. If both second coordinates were at least
111, their product would have second coordinate greater than 221064. -/
private theorem pell_min_y (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (he : x ^ 2 = 94 * y ^ 2 + 1) : 221064 ≤ y := by
  by_contra! hlt
  by_cases hsmall : y < 111
  · exact noSmallPell x y hy hsmall he
  let u : ℤ := x
  let v : ℤ := y
  have hu : 0 < u := by
    change 0 < (x : ℤ)
    exact_mod_cast (show (0 : ℕ) < x from hx)
  have hv : 0 < v := by
    change 0 < (y : ℤ)
    exact_mod_cast (show (0 : ℕ) < y from hy)
  have hvlt : v < 221064 := by
    change (y : ℤ) < 221064
    exact_mod_cast hlt
  have hvlarge : 111 ≤ v := by
    change 111 ≤ (y : ℤ)
    exact_mod_cast (le_of_not_gt hsmall)
  have hpell : u ^ 2 = 94 * v ^ 2 + 1 := by
    change (x : ℤ) ^ 2 = 94 * (y : ℤ) ^ 2 + 1
    exact_mod_cast he
  let r : ℤ := 2143295 * u - 94 * 221064 * v
  let s : ℤ := 221064 * u - 2143295 * v
  have hr : 0 < r := by
    apply sub_pos.mpr
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hpell, sq_nonneg v]
  have hs : 0 < s := by
    have hvsq := pow_lt_pow_left₀ hvlt hv.le (by decide : (2 : ℕ) ≠ 0)
    apply sub_pos.mpr
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hpell, hvsq]
  have hunit : u ^ 2 - 94 * v ^ 2 = 1 := by linarith only [hpell]
  have hcomp : r ^ 2 = 94 * s ^ 2 + 1 := by
    have hnorm : r ^ 2 - 94 * s ^ 2 = u ^ 2 - 94 * v ^ 2 := by
      dsimp [r, s]
      ring
    linarith only [hnorm, hunit]
  have hsecond : u * s + r * v = 221064 := by
    calc
      u * s + r * v = 221064 * (u ^ 2 - 94 * v ^ 2) := by dsimp [r, s]; ring
      _ = 221064 := by rw [hunit, mul_one]
  have hsSmall : s < 111 := by
    by_contra! hsLarge
    have hvprod : 111 * 111 ≤ v * s := mul_le_mul hvlarge hsLarge (by decide) hv.le
    have hl := mul_le_mul_of_nonneg_right (nine_mul_le_of_pell hu.le hpell) hs.le
    have hr := mul_le_mul_of_nonneg_right (nine_mul_le_of_pell hr.le hcomp) hv.le
    nlinarith only [hsecond, hvprod, hl, hr]
  have hrCast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr.le
  have hsCast : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hs.le
  have hsPos : 0 < s.toNat := by omega
  have hsLt : s.toNat < 111 := by omega
  have hcast : (r.toNat : ℤ) ^ 2 = 94 * (s.toNat : ℤ) ^ 2 + 1 := by
    simpa only [hrCast, hsCast] using hcomp
  exact noSmallPell r.toNat s.toNat hsPos hsLt (by exact_mod_cast hcast)

private theorem logFloor : (7288927/500000 : ℝ) ≤ Real.log 2143295 := by
  have h := Real.sum_range_le_log_div (x := (46143/4240447 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8, (46143/4240447 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (140375075794136376608632020840706218800521506084067047569856097328105434928657103042853716639645358656/12899672185289462775253583791289348110445344926449163959858551849989449583807976099470704664711881361715 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8, (46143/4240447 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at h
  rw [hp, show (1+(46143/4240447:ℝ))/(1-(46143/4240447:ℝ)) = (2143295/2097152:ℝ) by norm_num] at h
  have he : Real.log 2143295 = 21 * Real.log 2 + Real.log (2143295/2097152) := by
    rw [show (2143295 : ℝ) = 2^21*(2143295/2097152) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [h, Real.log_two_gt_d9]

theorem target_bound : target_pred (7288927/500000 : ℝ) := by
  intro x y h
  obtain ⟨hx,hy,he⟩ := h
  have hymin := pell_min_y x y hx hy he
  have hxy := Nat.pow_le_pow_left hymin 2
  have hxmin : 2143295 ≤ x := by
    by_contra! hn
    have hxl : x ≤ 2143294 := by omega
    have hsq := Nat.pow_le_pow_left hxl 2
    norm_num at hsq hxy
    omega
  exact logFloor.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hxmin))
end SharpBounds

#print axioms SharpBounds.target_bound

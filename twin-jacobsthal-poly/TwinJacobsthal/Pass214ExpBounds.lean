import Mathlib.Data.Complex.Exponential
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field

namespace TwinJacobsthal.Pass214
open scoped BigOperators
noncomputable section

noncomputable def expScale : ℕ := 10^20

private noncomputable def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

private theorem le_ceilDiv_mul (a : ℕ) {b : ℕ} (hb : 0<b) :
    a≤ceilDiv a b*b := by
  have h := Nat.mod_add_div (a+b-1) b
  have hm := Nat.mod_lt (a+b-1) hb
  unfold ceilDiv
  rw [Nat.mul_comm]
  omega

private noncomputable def seriesNum (a d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 16, ((15:ℕ).factorial/i.factorial)*a^i*d^(15-i)

private noncomputable def seriesDen (d : ℕ) : ℕ := (15:ℕ).factorial*d^15

private theorem series_ratio (a : ℕ) {d : ℕ} (hd : 0<d) :
    (seriesNum a d:ℝ)/seriesDen d =
      ∑ i ∈ Finset.range 16, ((a:ℝ)/d)^i/i.factorial := by
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  unfold seriesNum seriesDen
  rw [Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i≤15 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hf : (0:ℝ) < (i.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos i
  have hF : (0:ℝ)<(15:ℕ).factorial := by exact_mod_cast Nat.factorial_pos 15
  have hdiv : ((((15:ℕ).factorial/i.factorial:ℕ):ℝ))=((15:ℕ).factorial:ℝ)/i.factorial := by
    apply (eq_div_iff hf.ne').mpr
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hi')
  have he : (d:ℝ)^i*(d:ℝ)^(15-i)=(d:ℝ)^15 := by
    rw [← pow_add,Nat.add_sub_of_le hi']
  push_cast
  rw [hdiv]
  calc
    _ = (a:ℝ)^i*(d:ℝ)^(15-i)/((i.factorial:ℝ)*(d:ℝ)^15) := by
      field_simp [hdR.ne',hf.ne',hF.ne'] <;> ring
    _ = _ := by
      rw [div_pow,div_div,← he]
      field_simp [hdR.ne',hf.ne']
      ring

private noncomputable def startLower (a d : ℕ) := seriesNum a d*expScale/seriesDen d

private noncomputable def startUpper (a d : ℕ) := ceilDiv (seriesNum a d*expScale) (seriesDen d)+1000

private theorem taylor_error (x : ℝ) (hx : 0≤x) (hx' : x≤1/2) :
    Real.exp x≤(∑ i ∈ Finset.range 16, x^i/i.factorial)+1/10^17 := by
  have h := Real.exp_bound' hx (by linarith only [hx']) (n:=16) (by decide)
  have h' := pow_le_pow_left₀ hx hx' 16
  exact h.trans (add_le_add_left (by norm_num [Nat.factorial] at h' ⊢; linarith only [h']) _)

private theorem start_interval {a d : ℕ} (hd : 0<d) (ha : 2*a≤d) :
    (startLower a d:ℝ)/expScale≤Real.exp ((a:ℝ)/d) ∧
      Real.exp ((a:ℝ)/d)≤(startUpper a d:ℝ)/expScale := by
  have hD : 0<seriesDen d := Nat.mul_pos (Nat.factorial_pos _) (pow_pos hd _)
  have hDR : (0:ℝ)<seriesDen d := by exact_mod_cast hD
  have hS : (0:ℝ)<expScale := by norm_num [expScale]
  have hda : (0:ℝ)<d := by exact_mod_cast hd
  have hha : (2:ℝ)*a≤d := by exact_mod_cast ha
  have hx : (0:ℝ)≤(a:ℝ)/d := by positivity
  have hx' : (a:ℝ)/d≤1/2 := (div_le_iff₀ hda).mpr (by linarith only [hha])
  have hL : (startLower a d:ℝ)*seriesDen d≤(seriesNum a d:ℝ)*expScale := by
    exact_mod_cast Nat.div_mul_le_self (seriesNum a d*expScale) (seriesDen d)
  have hU : (seriesNum a d:ℝ)*expScale ≤
      ((ceilDiv (seriesNum a d*expScale) (seriesDen d):ℕ):ℝ)*seriesDen d := by
    exact_mod_cast le_ceilDiv_mul (seriesNum a d*expScale) hD
  have hLeft : (startLower a d:ℝ)/expScale≤(seriesNum a d:ℝ)/seriesDen d := by
    exact (div_le_div_iff₀ hS hDR).mpr hL
  have hRight : (seriesNum a d:ℝ)/seriesDen d≤
      ((ceilDiv (seriesNum a d*expScale) (seriesDen d):ℕ):ℝ)/expScale := by
    exact (div_le_div_iff₀ hDR hS).mpr hU
  refine ⟨hLeft.trans ?_,(taylor_error _ hx hx').trans ?_⟩
  · rw [series_ratio a hd]
    exact Real.sum_le_exp_of_nonneg hx 16
  · rw [← series_ratio a hd]
    unfold startUpper
    push_cast
    rw [add_div]
    exact add_le_add hRight (by norm_num [expScale])

private noncomputable def squareFloors : ℕ → ℕ → ℕ
  | 0,t => t
  | k+1,t => (squareFloors k t)^2/expScale

private noncomputable def squareCeils : ℕ → ℕ → ℕ
  | 0,t => t
  | k+1,t => ceilDiv ((squareCeils k t)^2) expScale

private theorem square_interval (k L U : ℕ) {x : ℝ} (hx : 0≤x)
    (hl : (L:ℝ)/expScale≤x) (hu : x≤(U:ℝ)/expScale) :
    (squareFloors k L:ℝ)/expScale≤x^(2^k:ℕ) ∧
      x^(2^k:ℕ)≤(squareCeils k U:ℝ)/expScale := by
  induction k with
  | zero => simpa [squareFloors,squareCeils] using ⟨hl,hu⟩
  | succ k ih =>
    have hS : (0:ℝ)<expScale := by norm_num [expScale]
    have hSn : 0<expScale := by decide +kernel
    have hfl : (squareFloors (k+1) L:ℝ)*expScale≤((squareFloors k L:ℕ):ℝ)^2 := by
      exact_mod_cast Nat.div_mul_le_self ((squareFloors k L)^2) expScale
    have hce : ((squareCeils k U:ℕ):ℝ)^2≤(squareCeils (k+1) U:ℝ)*expScale := by
      exact_mod_cast le_ceilDiv_mul ((squareCeils k U)^2) hSn
    rw [Nat.pow_succ,pow_mul]
    refine ⟨?_,?_⟩
    · calc
        _ ≤ ((squareFloors k L:ℝ)/expScale)^2 := by
          rw [div_pow]
          exact (div_le_div_iff₀ hS (sq_pos_of_pos hS)).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hfl hS.le])
        _ ≤ _ := pow_le_pow_left₀ (by positivity) ih.1 2
    · calc
        _ ≤ ((squareCeils k U:ℝ)/expScale)^2 :=
          pow_le_pow_left₀ (pow_nonneg hx _) ih.2 2
        _ ≤ _ := by
          rw [div_pow]
          exact (div_le_div_iff₀ (sq_pos_of_pos hS) hS).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hce hS.le])

noncomputable def expLowerTick (a b : ℕ) := squareFloors 9 (startLower a (512*b))

noncomputable def expUpperTick (a b : ℕ) := squareCeils 9 (startUpper a (512*b))

/-- Outward fixed-point enclosures for a nonnegative rational exponential. -/
theorem exp_tick_bounds {a b : ℕ} (hb : 0<b) (ha : a≤256*b) :
    (expLowerTick a b:ℝ)/expScale≤Real.exp ((a:ℝ)/b) ∧
      Real.exp ((a:ℝ)/b)≤(expUpperTick a b:ℝ)/expScale := by
  have hD : 0<512*b := by omega
  have hA : 2*a≤512*b := by omega
  have h := start_interval hD hA
  have hr := square_interval 9 (startLower a (512*b)) (startUpper a (512*b))
    (Real.exp_pos _).le h.1 h.2
  rw [← Real.exp_nat_mul] at hr
  have he : ((2^9:ℕ):ℝ)*((a:ℝ)/(512*b:ℕ))=(a:ℝ)/b := by
    have hbR : (b:ℝ)≠0 := by exact_mod_cast hb.ne'
    push_cast
    norm_num
    field_simp [hbR] <;> ring
  rw [he] at hr
  exact hr

end
end TwinJacobsthal.Pass214

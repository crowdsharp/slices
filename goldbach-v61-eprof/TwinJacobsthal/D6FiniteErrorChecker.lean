import TwinJacobsthal.QLinearCoefficientNumerics

open scoped BigOperators
namespace TwinJacobsthal

/-- Exact six-wheel divisor count below a natural cutoff. -/
def d6CountNat (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, if n.Coprime 6 then n.divisors.card else 0

/-- A finite cell is checked entirely with integers and rationals. -/
def D6ErrorCell (n k l r : ℕ) : Prop :=
  1≤n ∧ 2^k≤n ∧ n+1≤2^l ∧ r^2≤n ∧
  (d6CountNat (n+1) : ℚ)-(n:ℚ)*((k:ℚ)*(69/100)/9+1/4)≤(5/4)*(r:ℚ) ∧
  ((n:ℚ)+1)*((l:ℚ)*(7/10)/9+294/1000)-(d6CountNat n : ℚ)≤(5/4)*(r:ℚ)

instance (n k l r : ℕ) : Decidable (D6ErrorCell n k l r) := by
  unfold D6ErrorCell
  infer_instance

noncomputable section

theorem D6_eq_d6CountNat (N : ℕ) : D6 (N:ℝ)=(d6CountNat N:ℝ) := by
  simp only [D6, contourSum, contourBelow, Nat.ceil_natCast, d6Arithmetic_apply,
    d6CountNat, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n=0
  · subst n; simp
  · simp [Nat.pos_of_ne_zero hn]

theorem D6_monotone : Monotone D6 := by
  intro x y hxy
  rw [D6_eq_sum, D6_eq_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hn,hcop⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨mem_contourBelow.mpr
      ⟨(mem_contourBelow.mp hn).1, (mem_contourBelow.mp hn).2.trans_le hxy⟩,hcop⟩
  · intros; positivity

theorem D6_linear_coefficient_coarse_bounds :
    (1/4:ℝ)≤2*sixWheelEulerConstant/3-1/9 ∧
      2*sixWheelEulerConstant/3-1/9≤294/1000 := by
  constructor
  · rw [D6_linear_coefficient]
    have h3 : (1:ℝ)<Real.log 3 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr
        (Real.exp_one_lt_d9.trans (by norm_num))
    linarith [Real.one_half_lt_eulerMascheroniConstant, Real.log_two_gt_d9]
  · linarith [sixWheelEulerConstant_upper_pass32]

/-- A rational cell certificate bounds every real point, including both endpoints. -/
theorem D6ErrorCell_sound {n k l r : ℕ} (hc : D6ErrorCell n k l r)
    {x : ℝ} (hnx : (n:ℝ)≤x) (hxn : x≤(n:ℝ)+1) :
    |D6 x-D6LogMain x|≤(5/4)*Real.sqrt x := by
  rcases hc with ⟨hn,hk,hl,hr,hlo,hhi⟩
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn
  have hx : 1≤x := hnR.trans hnx
  have hkl : (k:ℝ)*(69/100)≤Real.log x := by
    have hp : (2:ℝ)^k≤x := (show (2:ℝ)^k≤(n:ℝ) by exact_mod_cast hk).trans hnx
    have h := Real.log_le_log (by positivity : (0:ℝ)<2^k) hp
    rw [Real.log_pow] at h
    have h2 : (69/100:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)).trans h
  have hlu : Real.log x≤(l:ℝ)*(7/10) := by
    have hp : x≤(2:ℝ)^l := hxn.trans (by exact_mod_cast hl)
    have h := Real.log_le_log (show 0<x by linarith) hp
    rw [Real.log_pow] at h
    have h2 : Real.log 2≤(7/10:ℝ) := by linarith [Real.log_two_lt_d9]
    exact h.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg l))
  have hmainlo : (n:ℝ)*((k:ℝ)*(69/100)/9+1/4)≤D6LogMain x := by
    unfold D6LogMain
    have h1 := mul_le_mul_of_nonneg_right hnx
      (show 0≤(k:ℝ)*(69/100)/9+1/4 by positivity)
    have h2 := mul_le_mul_of_nonneg_left
      (show (k:ℝ)*(69/100)/9+1/4≤Real.log x/9+(2*sixWheelEulerConstant/3-1/9) by
        linarith [D6_linear_coefficient_coarse_bounds.1]) (show 0≤x by linarith)
    nlinarith
  have hmainhi : D6LogMain x≤((n:ℝ)+1)*((l:ℝ)*(7/10)/9+294/1000) := by
    unfold D6LogMain
    have h1 := mul_le_mul_of_nonneg_left
      (show Real.log x/9+(2*sixWheelEulerConstant/3-1/9)≤(l:ℝ)*(7/10)/9+294/1000 by
        linarith [D6_linear_coefficient_coarse_bounds.2]) (show 0≤x by linarith)
    have h2 := mul_le_mul_of_nonneg_right hxn
      (show 0≤(l:ℝ)*(7/10)/9+294/1000 by positivity)
    nlinarith
  have hdlo : (d6CountNat n:ℝ)≤D6 x := by simpa only [D6_eq_d6CountNat] using D6_monotone hnx
  have hdhi : D6 x≤(d6CountNat (n+1):ℝ) := by
    have h : x≤((n+1:ℕ):ℝ) := by simpa using hxn
    simpa only [D6_eq_d6CountNat] using D6_monotone h
  have hcrlo : (d6CountNat (n+1):ℝ)-(n:ℝ)*((k:ℝ)*(69/100)/9+1/4)≤(5/4)*(r:ℝ) := by
    simpa only [Rat.cast_sub, Rat.cast_natCast, Rat.cast_mul, Rat.cast_add,
      Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr hlo
  have hcrhi : ((n:ℝ)+1)*((l:ℝ)*(7/10)/9+294/1000)-(d6CountNat n:ℝ)≤(5/4)*(r:ℝ) := by
    simpa only [Rat.cast_sub, Rat.cast_natCast, Rat.cast_mul, Rat.cast_add,
      Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr hhi
  have hrR : (r:ℝ)^2≤x := (show (r:ℝ)^2≤(n:ℝ) by exact_mod_cast hr).trans hnx
  have hrs : (r:ℝ)≤Real.sqrt x := (Real.le_sqrt (Nat.cast_nonneg _) (by linarith)).mpr hrR
  rw [abs_le]
  constructor <;> linarith

end
end TwinJacobsthal

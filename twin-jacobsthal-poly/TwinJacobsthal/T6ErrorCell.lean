import TwinJacobsthal.T6RefinedError

open scoped BigOperators
namespace TwinJacobsthal

def t6RationalSum (N : ℕ) : ℚ :=
  ∑ n ∈ Finset.range N, if n.Coprime 6 then (n.divisors.card:ℚ)/n else 0

def t6PolynomialLower (L : ℚ) : ℚ := L^2/18+(2*(60655630/100000000)/3)*L+4737/10000
def t6PolynomialUpper (U : ℚ) : ℚ := U^2/18+(2*(60655647/100000000)/3)*U+5416/10000

/-- Both closed endpoints and the complete interval between them are certified. -/
def T6ErrorCell (a b k l r : ℕ) : Prop :=
  0<a ∧ a≤b ∧ a≤2^k ∧ b≤2^l ∧ 0<r ∧ b≤r^4 ∧
  0≤rationalLogLowerFast a k ∧
  t6RationalSum b-t6PolynomialLower (rationalLogLowerFast a k)≤2/(r:ℚ) ∧
  t6PolynomialUpper (rationalLogUpperFast b l)-t6RationalSum a≤2/(r:ℚ)
instance (a b k l r : ℕ) : Decidable (T6ErrorCell a b k l r) := by
  unfold T6ErrorCell; infer_instance

noncomputable section

theorem T6_eq_t6RationalSum (N : ℕ) : T6 (N:ℝ)=(t6RationalSum N:ℝ) := by
  simp only [T6,contourSum,contourBelow,Nat.ceil_natCast,t6Arithmetic_apply,
    t6RationalSum,Rat.cast_sum,Rat.cast_zero,Rat.cast_div,Rat.cast_natCast,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n=0
  · subst n; simp
  · simp only [if_pos (Nat.pos_of_ne_zero hn)]
    split_ifs <;> simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_zero]

theorem T6_monotone : Monotone T6 := by
  intro x y hxy
  rw [T6_eq_sum,T6_eq_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hn,hcop⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨mem_contourBelow.mpr
      ⟨(mem_contourBelow.mp hn).1,(mem_contourBelow.mp hn).2.trans_le hxy⟩,hcop⟩
  · intros; positivity

theorem T6_polynomial_rational_bounds {L U x : ℝ}
    (hL : 0≤L) (hlo : L≤Real.log x) (hhi : Real.log x≤U) :
    L^2/18+(2*(60655630/100000000)/3)*L+4737/10000≤T6LogPolynomial x+T6EulerConstant ∧
    T6LogPolynomial x+T6EulerConstant≤U^2/18+(2*(60655647/100000000)/3)*U+5416/10000 := by
  have hg := sixWheelEulerConstant_enclosure_pass34
  have hc := T6EulerConstant_enclosure
  have hl0 : 0≤Real.log x := hL.trans hlo
  have hp := mul_le_mul hg.1 hlo hL (by linarith : 0≤sixWheelEulerConstant)
  have hq := mul_le_mul hg.2 hhi hl0 (by norm_num : (0:ℝ)≤60655647/100000000)
  have hs := pow_le_pow_left₀ hL hlo 2
  have ht := pow_le_pow_left₀ hl0 hhi 2
  unfold T6LogPolynomial
  constructor <;> nlinarith

theorem T6ErrorCell_sound {a b k l r : ℕ} (hc : T6ErrorCell a b k l r)
    {x : ℝ} (ha : (a:ℝ)≤x) (hb : x≤(b:ℝ)) :
    |T6 x-T6LogPolynomial x-T6EulerConstant|≤2*x^(-(1/4:ℝ)) := by
  rcases hc with ⟨ha0,hab,hak,hbl,hr,hbr,hL,he1,he2⟩
  have haR : (0:ℝ)<a := by exact_mod_cast ha0
  have hb0 : 0<b := ha0.trans_le hab
  have hx : 0<x := haR.trans_le ha
  have hlogL : (rationalLogLowerFast a k:ℝ)≤Real.log x := by
    rw [rationalLogLowerFast_eq ha0 hak]
    exact (rationalLogLowerPrecise_le_log ha0 hak).trans (Real.log_le_log haR ha)
  have hlogU : Real.log x≤(rationalLogUpperFast b l:ℝ) := by
    rw [rationalLogUpperFast_eq hb0 hbl]
    exact (Real.log_le_log hx hb).trans (log_le_rationalLogUpperPrecise hb0 hbl)
  have hp := T6_polynomial_rational_bounds ((Rat.cast_nonneg (K:=ℝ)).mpr hL) hlogL hlogU
  have hlo := T6_monotone ha
  have hhi := T6_monotone hb
  rw [T6_eq_t6RationalSum] at hlo hhi
  have he1R := (Rat.cast_le (K:=ℝ)).mpr he1
  have he2R := (Rat.cast_le (K:=ℝ)).mpr he2
  simp only [t6PolynomialLower,t6PolynomialUpper,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,
    Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] at he1R he2R
  have he : |T6 x-T6LogPolynomial x-T6EulerConstant|≤2/(r:ℝ) := by
    rw [abs_le]; constructor <;> linarith
  have hroot : x^(1/4:ℝ)≤(r:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (Nat.cast_nonneg _)
    rw [← Real.rpow_mul_natCast hx.le]; norm_num
    exact hb.trans (by exact_mod_cast hbr)
  apply he.trans
  rw [Real.rpow_neg hx.le]
  simpa only [div_eq_mul_inv] using
    div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (Real.rpow_pos_of_pos hx _) hroot

end
end TwinJacobsthal

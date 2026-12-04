import TwinJacobsthal.GFiniteFactorRows

namespace TwinJacobsthal

def gPolynomialLower (L : ℚ) : ℚ :=
  (6311570/100000000)*L^2+(51636958/100000000)*L+48120/100000
def gPolynomialUpper (U : ℚ) : ℚ :=
  (6311729/100000000)*U^2+(51647055/100000000)*U+56956/100000

/-- An exact rational check for a closed real interval, with outward-rounded endpoints. -/
def GUniformErrorCell (a b k l : ℕ) (A B : ℤ×ℤ) : Prop :=
  0<a ∧ a≤b ∧ a≤2^k ∧ b≤2^l ∧ 0≤rationalLogLowerFast a k ∧
  (B.2:ℚ)/1000000000000-gPolynomialLower (rationalLogLowerFast a k)≤1 ∧
  gPolynomialUpper (rationalLogUpperFast b l)-(A.1:ℚ)/1000000000000≤1
instance (a b k l : ℕ) (A B : ℤ×ℤ) : Decidable (GUniformErrorCell a b k l A B) := by
  unfold GUniformErrorCell; infer_instance

noncomputable section

theorem G2_polynomial_rational_bounds {L U x : ℝ}
    (hL : 0≤L) (hlo : L≤Real.log x) (hhi : Real.log x≤U) :
    (6311570/100000000)*L^2+(51636958/100000000)*L+48120/100000≤G2MainPolynomial x ∧
    G2MainPolynomial x≤(6311729/100000000)*U^2+(51647055/100000000)*U+56956/100000 := by
  have ha := gContourLeadingCoefficient_enclosure
  have hb := gContourLogCoefficient_enclosure
  have hc := gContourConstantCoefficient_enclosure
  have hl0 : 0≤Real.log x := hL.trans hlo
  have hs := pow_le_pow_left₀ hL hlo 2
  have ht := pow_le_pow_left₀ hl0 hhi 2
  have hal := mul_le_mul ha.1 hs (sq_nonneg L) (by linarith : 0≤gContourLeadingCoefficient)
  have hau := mul_le_mul ha.2 ht (sq_nonneg (Real.log x)) (by norm_num : (0:ℝ)≤6311729/100000000)
  have hbl := mul_le_mul hb.1 hlo hL (by linarith : 0≤gContourLogCoefficient)
  have hbu := mul_le_mul hb.2 hhi hl0 (by norm_num : (0:ℝ)≤51647055/100000000)
  unfold G2MainPolynomial
  constructor <;> linarith

/-- Every point of the interval is covered; the summatory function need not be continuous. -/
theorem GUniformErrorCell_sound {a b k l : ℕ} {A B : ℤ×ℤ}
    (hc : GUniformErrorCell a b k l A B)
    (hA : RationalSumBracket gContourArithmetic a A)
    (hB : RationalSumBracket gContourArithmetic b B)
    {x : ℝ} (ha : (a:ℝ)≤x) (hb : x≤(b:ℝ)) :
    |G2 x-G2MainPolynomial x|≤1 := by
  rcases hc with ⟨ha0,hab,hak,hbl,hL,he1,he2⟩
  have haR : (0:ℝ)<a := by exact_mod_cast ha0
  have hb0 : 0<b := ha0.trans_le hab
  have hx : 0<x := haR.trans_le ha
  have hlogL : (rationalLogLowerFast a k:ℝ)≤Real.log x := by
    rw [rationalLogLowerFast_eq ha0 hak]
    exact (rationalLogLowerPrecise_le_log ha0 hak).trans (Real.log_le_log haR ha)
  have hlogU : Real.log x≤(rationalLogUpperFast b l:ℝ) := by
    rw [rationalLogUpperFast_eq hb0 hbl]
    exact (Real.log_le_log hx hb).trans (log_le_rationalLogUpperPrecise hb0 hbl)
  have hp := G2_polynomial_rational_bounds ((Rat.cast_nonneg (K:=ℝ)).mpr hL) hlogL hlogU
  have hlo := (G2_of_rationalSumBracket hA).1.trans (G2_monotone ha)
  have hhi := (G2_monotone hb).trans (G2_of_rationalSumBracket hB).2
  have he1R := (Rat.cast_le (K:=ℝ)).mpr he1
  have he2R := (Rat.cast_le (K:=ℝ)).mpr he2
  simp only [gPolynomialLower,gPolynomialUpper,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,
    Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,Rat.cast_intCast,Rat.cast_one] at he1R he2R
  rw [abs_le]
  constructor <;> linarith

/-- Prefix invariant: the exact arithmetic sum and every real cutoff up to it. -/
def GUniformPrefix (N : ℕ) (B : ℤ×ℤ) : Prop :=
  RationalSumBracket gContourArithmetic N B ∧
    ∀ x : ℝ,1≤x → x≤(N:ℝ) → |G2 x-G2MainPolynomial x|≤1

theorem gUniformPrefix_one : GUniformPrefix 1 (0,1) := by
  constructor
  · norm_num [RationalSumBracket,Finset.sum_range_succ]
  · intro x hx hx1
    have he : x=1 := by norm_num at hx1; linarith
    subst x
    have h0 : G2 1=0 := contourSum_eq_zero_of_le_one _ (le_refl _)
    rw [h0,G2MainPolynomial]
    norm_num only [Real.log_one,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add,zero_sub,abs_neg]
    have hc := gContourConstantCoefficient_enclosure
    rw [abs_le]
    constructor <;> linarith

/-- Every new block checks factorization, arithmetic rounding, and the intervening real interval. -/
theorem gUniformPrefix_step {n k a b : ℕ} {B C : ℤ×ℤ} {rows : List (List ℕ)}
    (hB : GUniformPrefix n B)
    (hc : rows.length=k ∧ gFactorRowsRun n rows B=some C ∧
      GUniformErrorCell n (n+k) a b B C) : GUniformPrefix (n+k) C := by
  have hC := gFactorRowsRun_sound hB.1 hc.2.1
  rw [hc.1] at hC
  refine ⟨hC,?_⟩
  intro x hx hxN
  by_cases hxn : x≤(n:ℝ)
  · exact hB.2 x hx hxn
  · exact GUniformErrorCell_sound hc.2.2 hB.1 hC (le_of_not_ge hxn) hxN

end
end TwinJacobsthal

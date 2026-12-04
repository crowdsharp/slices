import TwinJacobsthal.Pass168Factorial
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.LinearCombination

namespace TwinJacobsthal.Pass168
open scoped BigOperators
noncomputable section

/-- The exact step function is the integer sum used by the checkers plus
the final rational correction. -/
theorem mobius_step_eval (u : ℕ) :
    mobiusStep u = (baseMobiusInteger u:ℚ) + c155Exact*(u/155:ℕ) := by
  unfold mobiusStep
  rw [show Finset.Icc 1 155 = insert 155 (Finset.Icc 1 154) by decide +kernel,
    Finset.sum_insert (show 155 ∉ Finset.Icc 1 154 by decide +kernel),
    base_mobius_integer_eq_sum,Int.cast_sum]
  have h : (∑ d ∈ Finset.Icc 1 154, mobCoeff d * (u/d:ℕ)) =
      ∑ d ∈ Finset.Icc 1 154, ((mobius154 d * ((u/d:ℕ):ℤ):ℤ):ℚ) := by
    apply Finset.sum_congr rfl
    intro d hd
    simp only [mobCoeff,if_pos (Finset.mem_Icc.mp hd).2,Int.cast_mul,Int.cast_natCast]
  rw [h]
  simp only [show mobCoeff 155 = c155Exact by rfl, add_comm]


private theorem nat_le_rounding_multiple (n d : ℕ) (hd : 0 < d) :
    n ≤ (n+d-1)/d*d := by
  have h := Nat.mod_add_div (n+d-1) d
  have hr := Nat.mod_lt (n+d-1) hd
  rw [Nat.mul_comm] at h
  omega

private theorem scaled_rounding_le (diff u : ℕ) (hu : 0 < u) :
    (diff:ℚ)/10^9 ≤
      (((diff*scaleW + u*(u+1)*1000000000-1)/(u*(u+1)*1000000000):ℕ):ℚ)*
        (u:ℚ)*((u:ℚ)+1)/10^12 := by
  let den := u*(u+1)*1000000000
  have hd : 0 < den := by dsimp [den]; positivity
  have h := nat_le_rounding_multiple (diff*scaleW) den hd
  have hc : (diff:ℚ)*10^12 ≤ (((diff*scaleW+den-1)/den:ℕ):ℚ)*
      ((u:ℚ)*((u:ℚ)+1)*10^9) := by
    have h' : ((diff*scaleW:ℕ):ℚ) ≤ (((diff*scaleW+den-1)/den:ℕ):ℚ)*(den:ℚ) := by
      exact_mod_cast h
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,scaleW,den,Nat.cast_ofNat] using h'
  change _ ≤ (((diff*scaleW+den-1)/den:ℕ):ℚ)*(u:ℚ)*((u:ℚ)+1)/10^12
  linear_combination (1/10^21:ℚ)*hc

theorem positive_step_discrepancy_le {u : ℕ} (hu : 0 < u) (hu' : u < 16384) :
    mobiusStep u - 1 ≤ (posTermScaled u:ℚ)*(u:ℚ)*((u:ℚ)+1)/10^12 := by
  let b : ℤ := baseMobiusInteger u * scaleC155 + c155HiInt*((u/155:ℕ):ℤ)
  have hCoeff := mul_le_mul_of_nonneg_right c155_enclosure.2 (Nat.cast_nonneg (α:=ℚ) (u/155))
  have hb : mobiusStep u ≤ (b:ℚ)/10^9 := by
    rw [mobius_step_eval]
    calc
      _ ≤ (baseMobiusInteger u:ℚ) + ((c155HiInt:ℚ)/scaleC155)*(u/155:ℕ) :=
        add_le_add_left hCoeff _
      _ = _ := by unfold b scaleC155; simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]; ring
  unfold posTermScaled
  rw [if_neg (by omega : ¬ (u=0 ∨ 16384≤u))]
  change _ ≤ ((if scaleC155 < b then
        ((b-scaleC155).toNat*scaleW+u*(u+1)*1000000000-1)/(u*(u+1)*1000000000)
      else 0 : ℕ):ℚ)*(u:ℚ)*((u:ℚ)+1)/10^12
  by_cases h : scaleC155 < b
  · rw [if_pos h]
    have hdiff := Int.toNat_of_nonneg (show 0 ≤ b-scaleC155 by omega)
    have hdiff' : (((b-scaleC155).toNat:ℕ):ℚ) = (b:ℚ)-10^9 := by
      exact_mod_cast (show ((b-scaleC155).toNat:ℤ) = b-1000000000 by exact hdiff)
    have hR := scaled_rounding_le (b-scaleC155).toNat u hu
    rw [hdiff'] at hR
    linarith only [hb,hR]
  · rw [if_neg h]
    have hreal : (b:ℚ) ≤ 10^9 := by exact_mod_cast (show b ≤ 1000000000 from le_of_not_gt h)
    norm_num
    linarith only [hreal,hb]

theorem negative_step_discrepancy_le {u : ℕ} (hu : 0 < u) (hu' : u < 16384) :
    1 - mobiusStep u ≤ (negTermScaled u:ℚ)*(u:ℚ)*((u:ℚ)+1)/10^12 := by
  let b : ℤ := baseMobiusInteger u * scaleC155 + c155LoInt*((u/155:ℕ):ℤ)
  have hCoeff := mul_le_mul_of_nonneg_right c155_enclosure.1 (Nat.cast_nonneg (α:=ℚ) (u/155))
  have hb : (b:ℚ)/10^9 ≤ mobiusStep u := by
    rw [mobius_step_eval]
    calc
      _ = (baseMobiusInteger u:ℚ) + ((c155LoInt:ℚ)/scaleC155)*(u/155:ℕ) := by
        unfold b scaleC155; simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]; ring
      _ ≤ _ := add_le_add_left hCoeff _
  unfold negTermScaled
  rw [if_neg (by omega : ¬ (u=0 ∨ 16384≤u))]
  change _ ≤ ((if b < scaleC155 then
        ((scaleC155-b).toNat*scaleW+u*(u+1)*1000000000-1)/(u*(u+1)*1000000000)
      else 0 : ℕ):ℚ)*(u:ℚ)*((u:ℚ)+1)/10^12
  by_cases h : b < scaleC155
  · rw [if_pos h]
    have hdiff := Int.toNat_of_nonneg (show 0 ≤ scaleC155-b by omega)
    have hdiff' : (((scaleC155-b).toNat:ℕ):ℚ) = 10^9-(b:ℚ) := by
      exact_mod_cast (show ((scaleC155-b).toNat:ℤ) = 1000000000-b by exact hdiff)
    have hR := scaled_rounding_le (scaleC155-b).toNat u hu
    rw [hdiff'] at hR
    linarith only [hb,hR]
  · rw [if_neg h]
    have hreal : (10^9:ℚ) ≤ b := by exact_mod_cast (show 1000000000 ≤ b from le_of_not_gt h)
    norm_num
    linarith only [hreal,hb]

end
end TwinJacobsthal.Pass168

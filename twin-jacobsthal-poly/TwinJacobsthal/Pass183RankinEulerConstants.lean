import TwinJacobsthal.Pass183RankinEulerTail
import TwinJacobsthal.Pass183RankinEulerProducts7
import TwinJacobsthal.Pass182RankinEnvelope

namespace TwinJacobsthal.Pass183
open scoped BigOperators
open Pass182

theorem rankin_euler_majorant_head_tail (W : ℕ) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    rankinEulerMajorant W k ≤ rankinEulerMajorant 9999 k * Real.exp (16*(k:ℝ)/(30*9959)) := by
  let P := rankinEulerPrimes W
  let A := P.filter (fun p => ¬ 10000 ≤ p)
  let B := P.filter (10000 ≤ ·)
  let f (p : ℕ) := 1+rankinEulerWeight k p/(p:ℝ)
  have hA : A ⊆ rankinEulerPrimes 9999 := by
    intro p hp
    obtain ⟨hpP,hsmall⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpI,hpr⟩ := Finset.mem_filter.mp hpP
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpI).1,by omega⟩,hpr⟩
  have h₀ : 0 ≤ ∏ p ∈ B, f p := by
    apply Finset.prod_nonneg
    intro p hp
    have h₅ : 5 ≤ p := (by decide : 5 ≤ 10000).trans (Finset.mem_filter.mp hp).2
    exact add_nonneg zero_le_one (div_nonneg (rankin_euler_weight_nonneg h₅) (by positivity))
  have hf (p : ℕ) (hp : p ∈ rankinEulerPrimes 9999) : 1 ≤ f p :=
    le_add_of_nonneg_right (div_nonneg
      (rankin_euler_weight_nonneg (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1) (by positivity))
  have hhead : (∏ p ∈ A, f p) ≤ rankinEulerMajorant 9999 k := by
    change _ ≤ ∏ p ∈ rankinEulerPrimes 9999, f p
    rw [← Finset.prod_sdiff hA]
    apply le_mul_of_one_le_left
    · exact Finset.prod_nonneg fun p hp => zero_le_one.trans (hf p (hA hp))
    · calc
        (1:ℝ) = ∏ _p ∈ rankinEulerPrimes 9999 \ A, (1:ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) fun p hp =>
          hf p (Finset.mem_sdiff.mp hp).1
  have hhead₀ : 0 ≤ rankinEulerMajorant 9999 k :=
    Finset.prod_nonneg fun p hp => zero_le_one.trans (hf p hp)
  rw [rankinEulerMajorant, ← Finset.prod_filter_not_mul_prod_filter _ (10000 ≤ ·)]
  exact mul_le_mul hhead (rankin_euler_tail_product hk W) h₀ hhead₀

/-- Both manuscript Euler constants, uniform in the finite cutoff. -/
theorem rankin_euler_constants (W : ℕ) :
    rankinEulerMajorant W 1 ≤ (12845/10000:ℝ) ∧ rankinEulerMajorant W 2 ≤ (17877/10000:ℝ) := by
  have hh₁ : rankinEulerMajorant 9999 1 ≤ (1284397/10^6:ℝ) := by
    rw [← rankin_euler_head_eq]
    refine rankinEulerThrough39_1.trans ?_
    norm_num
  have hh₂ : rankinEulerMajorant 9999 2 ≤ (1787475/10^6:ℝ) := by
    rw [← rankin_euler_head_eq]
    refine rankinEulerThrough39_2.trans ?_
    norm_num
  constructor
  · refine (rankin_euler_majorant_head_tail W (Or.inl rfl)).trans ?_
    have he := Real.exp_bound_div_one_sub_of_interval (x:=(16:ℝ)/(30*9959)) (by norm_num) (by norm_num)
    simp only [Nat.cast_one,mul_one]
    exact (mul_le_mul hh₁ he (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  · refine (rankin_euler_majorant_head_tail W (Or.inr rfl)).trans ?_
    have he := Real.exp_bound_div_one_sub_of_interval (x:=(16:ℝ)*2/(30*9959)) (by norm_num) (by norm_num)
    simp only [Nat.cast_ofNat]
    exact (mul_le_mul hh₂ he (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

theorem rankin_explicit_cofactor_envelope {U x : ℕ} (hx : 2 ≤ x)
    {ξ : ℝ} (hξ : 1 < ξ) (hξx : ξ ≤ (x:ℝ)) (hW : 0 < (U+2)/(x+1)) :
    ((Pass181.rankinCofactorCandidates U x).card:ℝ) ≤
      rankinCofactorEnvelope U ((U+2)/(x+1)) ξ (12845/10000) (17877/10000) :=
  rankin_cofactor_envelope_of_euler hx hξ hξx hW (rankin_euler_constants _).1 (rankin_euler_constants _).2

end TwinJacobsthal.Pass183

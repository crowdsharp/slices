import Goldbach.Rung8SourceEndpoints
import Goldbach.RationalNormalizedJ
import Goldbach.Rung7JointCount

/-! Actual ninth-stage levels and five truncated source prefixes. -/
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung8
open ArithmeticSupports SelbergCounting LogGridDP LogDP

def Wq (q : ℕ) : ℝ := (level DFixed.toNat (10^15) q : ℝ)

theorem source_levels : level DFixed.toNat (10^15) 5=5630 ∧
    level DFixed.toNat (10^15) 7=4758 ∧
    level DFixed.toNat (10^15) 11=3795 ∧
    level DFixed.toNat (10^15) 13=3491 ∧
    level DFixed.toNat (10^15) 17=3053 ∧
    level DFixed.toNat (10^15) 19=2888 ∧
    level DFixed.toNat (10^15) 23=2625 ∧
    level DFixed.toNat (10^15) 29=2337 ∧
    level DFixed.toNat (10^15) 31=2261 ∧
    globalLevel DFixed.toNat (10^15)=5630 := by
  rw [fixed_endpoints.2.1]
  change level 158489319246111093519069 (10^15) 5=5630 ∧
    level 158489319246111093519069 (10^15) 7=4758 ∧
    level 158489319246111093519069 (10^15) 11=3795 ∧
    level 158489319246111093519069 (10^15) 13=3491 ∧
    level 158489319246111093519069 (10^15) 17=3053 ∧
    level 158489319246111093519069 (10^15) 19=2888 ∧
    level 158489319246111093519069 (10^15) 23=2625 ∧
    level 158489319246111093519069 (10^15) 29=2337 ∧
    level 158489319246111093519069 (10^15) 31=2261 ∧
    globalLevel 158489319246111093519069 (10^15)=5630
  have h5 : Nat.sqrt (158489319246111093519069/(5*10^15))=5630 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h7 : Nat.sqrt (158489319246111093519069/(7*10^15))=4758 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h11 : Nat.sqrt (158489319246111093519069/(11*10^15))=3795 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h13 : Nat.sqrt (158489319246111093519069/(13*10^15))=3491 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h17 : Nat.sqrt (158489319246111093519069/(17*10^15))=3053 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h19 : Nat.sqrt (158489319246111093519069/(19*10^15))=2888 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h23 : Nat.sqrt (158489319246111093519069/(23*10^15))=2625 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h29 : Nat.sqrt (158489319246111093519069/(29*10^15))=2337 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h31 : Nat.sqrt (158489319246111093519069/(31*10^15))=2261 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  simp only [level,globalLevel,h5,h7,h11,h13,h17,h19,h23,h29,h31]
  decide +kernel

theorem source_levels_bounded {q : ℕ} (hq : 5≤q) :
    1≤level DFixed.toNat (10^15) q ∧ level DFixed.toNat (10^15) q≤5630 := by
  refine ⟨level_ge_one _ _ _,?_⟩
  have h := level_le_global DFixed.toNat (by norm_num : 0<(10^15 : ℕ)) hq
  rwa [source_levels.2.2.2.2.2.2.2.2.2] at h

theorem W_values : Wq 5=5630 ∧ Wq 7=4758 ∧ Wq 11=3795 ∧ Wq 13=3491 ∧ Wq 17=3053 ∧ Wq 19=2888 ∧ Wq 23=2625 ∧ Wq 29=2337 ∧ Wq 31=2261 := by
  simp only [Wq,source_levels.1,source_levels.2.1,source_levels.2.2.1,source_levels.2.2.2.1,source_levels.2.2.2.2.1,source_levels.2.2.2.2.2.1,source_levels.2.2.2.2.2.2.1,source_levels.2.2.2.2.2.2.2.1,source_levels.2.2.2.2.2.2.2.2.1]
  norm_num

theorem prefix_values : buchstabPrefix ∅ primes.toFinset 5=∅ ∧
    buchstabPrefix ∅ primes.toFinset 7={5} ∧
    buchstabPrefix ∅ primes.toFinset 11={5,7} ∧
    buchstabPrefix ∅ primes.toFinset 13={5,7,11} ∧
    buchstabPrefix ∅ primes.toFinset 17={5,7,11,13} ∧
    buchstabPrefix ∅ primes.toFinset 19={5,7,11,13,17} ∧
    buchstabPrefix ∅ primes.toFinset 23={5,7,11,13,17,19} ∧
    buchstabPrefix ∅ primes.toFinset 29={5,7,11,13,17,19,23} ∧
    buchstabPrefix ∅ primes.toFinset 31={5,7,11,13,17,19,23,29} := by
  norm_num [buchstabPrefix,primes,Finset.filter_insert,Finset.filter_singleton]

theorem density_exact : sieveDensity primes.toFinset=(32805/176111 : ℝ) := by
  norm_num [sieveDensity,primes]

theorem prefix17_truncated : Wq 17<(primeProduct (buchstabPrefix ∅ primes.toFinset 17) : ℝ) := by
  rw [W_values.2.2.2.2.1,prefix_values.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix17_normalized : normalizedJ ({5,7,11,13} : Finset ℕ) 3053=(4989/5005 : ℝ) := by
  have h : rationalNormalizedJ ({5,7,11,13} : Finset ℕ) 3053=(4989/5005 : ℚ) := by decide +kernel
  have hc := normalizedJ_eq_of_rational h
  norm_num at hc
  exact hc

theorem prefix19_truncated : Wq 19<(primeProduct (buchstabPrefix ∅ primes.toFinset 19) : ℝ) := by
  rw [W_values.2.2.2.2.2.1,prefix_values.2.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix19_normalized : normalizedJ ({5,7,11,13,17} : Finset ℕ) 2888=(16873/17017 : ℝ) := by
  have h : rationalNormalizedJ ({5,7,11,13,17} : Finset ℕ) 2888=(16873/17017 : ℚ) := by decide +kernel
  have hc := normalizedJ_eq_of_rational h
  norm_num at hc
  exact hc

theorem prefix23_truncated : Wq 23<(primeProduct (buchstabPrefix ∅ primes.toFinset 23) : ℝ) := by
  rw [W_values.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix23_normalized : normalizedJ ({5,7,11,13,17,19} : Finset ℕ) 2625=(1587631/1616615 : ℝ) := by
  have h : rationalNormalizedJ ({5,7,11,13,17,19} : Finset ℕ) 2625=(1587631/1616615 : ℚ) := by decide +kernel
  have hc := normalizedJ_eq_of_rational h
  norm_num at hc
  exact hc

theorem prefix29_truncated : Wq 29<(primeProduct (buchstabPrefix ∅ primes.toFinset 29) : ℝ) := by
  rw [W_values.2.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix29_normalized : normalizedJ ({5,7,11,13,17,19,23} : Finset ℕ) 2337=(5144823/5311735 : ℝ) := by
  have h : rationalNormalizedJ ({5,7,11,13,17,19,23} : Finset ℕ) 2337=(5144823/5311735 : ℚ) := by decide +kernel
  have hc := normalizedJ_eq_of_rational h
  norm_num at hc
  exact hc

theorem prefix31_truncated : Wq 31<(primeProduct (buchstabPrefix ∅ primes.toFinset 31) : ℝ) := by
  rw [W_values.2.2.2.2.2.2.2.2,prefix_values.2.2.2.2.2.2.2.2]
  norm_num [primeProduct]

theorem prefix31_normalized : normalizedJ ({5,7,11,13,17,19,23,29} : Finset ℕ) 2261=(60418341/63428365 : ℝ) := by
  have h : rationalNormalizedJ ({5,7,11,13,17,19,23,29} : Finset ℕ) 2261=(60418341/63428365 : ℚ) := by decide +kernel
  have hc := normalizedJ_eq_of_rational h
  norm_num at hc
  exact hc

theorem prefix_normalized_values :
    normalizedJ (buchstabPrefix ∅ primes.toFinset 5) (Wq 5)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 7) (Wq 7)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 11) (Wq 11)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 13) (Wq 13)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 17) (Wq 17)=(4989/5005 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 19) (Wq 19)=(16873/17017 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 23) (Wq 23)=(1587631/1616615 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 29) (Wq 29)=(5144823/5311735 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 31) (Wq 31)=(60418341/63428365 : ℝ) := by
  rw [prefix_values.1,prefix_values.2.1,prefix_values.2.2.1,prefix_values.2.2.2.1,prefix_values.2.2.2.2.1,prefix_values.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.2,
    W_values.1,W_values.2.1,W_values.2.2.1,W_values.2.2.2.1,W_values.2.2.2.2.1,W_values.2.2.2.2.2.1,W_values.2.2.2.2.2.2.1,W_values.2.2.2.2.2.2.2.1,W_values.2.2.2.2.2.2.2.2]
  refine ⟨?_,?_,?_,?_, prefix17_normalized,prefix19_normalized,prefix23_normalized,prefix29_normalized,prefix31_normalized⟩
  · exact normalized_full_product (by simp) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])

theorem baseline_loss_exact : buchstabBaselineLoss ∅ primes.toFinset Wq=(7071100686566781122387607826528/716819116031690086019022914247255 : ℝ) := by
  have h5 := prefix_normalized_values.1
  rw [prefix_values.1] at h5
  have h7 := prefix_normalized_values.2.1
  rw [prefix_values.2.1] at h7
  have h11 := prefix_normalized_values.2.2.1
  rw [prefix_values.2.2.1] at h11
  have h13 := prefix_normalized_values.2.2.2.1
  rw [prefix_values.2.2.2.1] at h13
  have h17 := prefix_normalized_values.2.2.2.2.1
  rw [prefix_values.2.2.2.2.1] at h17
  have h19 := prefix_normalized_values.2.2.2.2.2.1
  rw [prefix_values.2.2.2.2.2.1] at h19
  have h23 := prefix_normalized_values.2.2.2.2.2.2.1
  rw [prefix_values.2.2.2.2.2.2.1] at h23
  have h29 := prefix_normalized_values.2.2.2.2.2.2.2.1
  rw [prefix_values.2.2.2.2.2.2.2.1] at h29
  have h31 := prefix_normalized_values.2.2.2.2.2.2.2.2
  rw [prefix_values.2.2.2.2.2.2.2.2] at h31
  simp only [buchstabBaselineLoss,Finset.empty_union]
  simp only [primes,List.toFinset_cons,List.toFinset_nil] at h5 h7 h11 h13 h17 h19 h23 h29 h31 ⊢
  norm_num [h5,h7,h11,h13,h17,h19,h23,h29,h31,buchstabPrefix,Finset.filter_insert,Finset.filter_singleton,sieveDensity]

theorem baseline_loss_positive : 0<buchstabBaselineLoss ∅ primes.toFinset Wq := by
  rw [baseline_loss_exact]
  norm_num

theorem main_loss_normalized_upper (M : ℕ) :
    buchstabMainLoss M ∅ primes.toFinset Wq≤goldbachDensity M primes.toFinset*(7071100686566781122387607826528/716819116031690086019022914247255 : ℝ) := by
  have h := buchstabMainLoss_le_baseline M (P:=∅) (Q:=primes.toFinset)
    (by simpa using primes_valid) Wq (fun q _ => by
      change (1 : ℝ)≤(level DFixed.toNat (10^15) q : ℝ)
      exact_mod_cast level_ge_one DFixed.toNat (10^15) q)
  simpa only [Finset.empty_union,baseline_loss_exact] using h

end Rung8
end SourcePower
end Goldbach

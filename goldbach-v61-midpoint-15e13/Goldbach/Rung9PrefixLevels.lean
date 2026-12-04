import Goldbach.Rung9SourceEndpoints
import Goldbach.RationalNormalizedJ

/-! Actual tenth-stage levels and eight truncated source prefixes. -/
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung9
open ArithmeticSupports SelbergCounting LogGridDP LogDP

def Wq (q : ℕ) : ℝ := (level DFixed.toNat (10^15) q : ℝ)

theorem source_levels : level DFixed.toNat (10^15) 5=9026 ∧
    level DFixed.toNat (10^15) 7=7628 ∧
    level DFixed.toNat (10^15) 11=6085 ∧
    level DFixed.toNat (10^15) 13=5597 ∧
    level DFixed.toNat (10^15) 17=4895 ∧
    level DFixed.toNat (10^15) 19=4630 ∧
    level DFixed.toNat (10^15) 23=4208 ∧
    level DFixed.toNat (10^15) 29=3748 ∧
    level DFixed.toNat (10^15) 31=3625 ∧
    level DFixed.toNat (10^15) 37=3318 ∧
    level DFixed.toNat (10^15) 41=3152 ∧
    level DFixed.toNat (10^15) 43=3077 ∧
    globalLevel DFixed.toNat (10^15)=9026 := by
  rw [fixed_endpoints.2.1]
  change level 407380277804112184861190 (10^15) 5=9026 ∧
    level 407380277804112184861190 (10^15) 7=7628 ∧
    level 407380277804112184861190 (10^15) 11=6085 ∧
    level 407380277804112184861190 (10^15) 13=5597 ∧
    level 407380277804112184861190 (10^15) 17=4895 ∧
    level 407380277804112184861190 (10^15) 19=4630 ∧
    level 407380277804112184861190 (10^15) 23=4208 ∧
    level 407380277804112184861190 (10^15) 29=3748 ∧
    level 407380277804112184861190 (10^15) 31=3625 ∧
    level 407380277804112184861190 (10^15) 37=3318 ∧
    level 407380277804112184861190 (10^15) 41=3152 ∧
    level 407380277804112184861190 (10^15) 43=3077 ∧
    globalLevel 407380277804112184861190 (10^15)=9026
  have h5 : Nat.sqrt (407380277804112184861190/(5*10^15))=9026 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h7 : Nat.sqrt (407380277804112184861190/(7*10^15))=7628 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h11 : Nat.sqrt (407380277804112184861190/(11*10^15))=6085 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h13 : Nat.sqrt (407380277804112184861190/(13*10^15))=5597 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h17 : Nat.sqrt (407380277804112184861190/(17*10^15))=4895 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h19 : Nat.sqrt (407380277804112184861190/(19*10^15))=4630 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h23 : Nat.sqrt (407380277804112184861190/(23*10^15))=4208 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h29 : Nat.sqrt (407380277804112184861190/(29*10^15))=3748 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h31 : Nat.sqrt (407380277804112184861190/(31*10^15))=3625 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h37 : Nat.sqrt (407380277804112184861190/(37*10^15))=3318 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h41 : Nat.sqrt (407380277804112184861190/(41*10^15))=3152 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h43 : Nat.sqrt (407380277804112184861190/(43*10^15))=3077 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  simp only [level,globalLevel,h5,h7,h11,h13,h17,h19,h23,h29,h31,h37,h41,h43]
  decide +kernel

theorem source_levels_bounded {q : ℕ} (hq : 5≤q) :
    1≤level DFixed.toNat (10^15) q ∧ level DFixed.toNat (10^15) q≤9026 := by
  refine ⟨level_ge_one _ _ _,?_⟩
  have h := level_le_global DFixed.toNat (by norm_num : 0<(10^15 : ℕ)) hq
  rwa [source_levels.2.2.2.2.2.2.2.2.2.2.2.2] at h

theorem W_values : Wq 5=9026 ∧ Wq 7=7628 ∧ Wq 11=6085 ∧ Wq 13=5597 ∧ Wq 17=4895 ∧ Wq 19=4630 ∧ Wq 23=4208 ∧ Wq 29=3748 ∧ Wq 31=3625 ∧ Wq 37=3318 ∧ Wq 41=3152 ∧ Wq 43=3077 := by
  simp only [Wq,source_levels.1,source_levels.2.1,source_levels.2.2.1,source_levels.2.2.2.1,source_levels.2.2.2.2.1,source_levels.2.2.2.2.2.1,source_levels.2.2.2.2.2.2.1,source_levels.2.2.2.2.2.2.2.1,source_levels.2.2.2.2.2.2.2.2.1,source_levels.2.2.2.2.2.2.2.2.2.1,source_levels.2.2.2.2.2.2.2.2.2.2.1,source_levels.2.2.2.2.2.2.2.2.2.2.2.1]
  norm_num

theorem prefix_values : buchstabPrefix ∅ primes.toFinset 5=∅ ∧
    buchstabPrefix ∅ primes.toFinset 7={5} ∧
    buchstabPrefix ∅ primes.toFinset 11={5,7} ∧
    buchstabPrefix ∅ primes.toFinset 13={5,7,11} ∧
    buchstabPrefix ∅ primes.toFinset 17={5,7,11,13} ∧
    buchstabPrefix ∅ primes.toFinset 19={5,7,11,13,17} ∧
    buchstabPrefix ∅ primes.toFinset 23={5,7,11,13,17,19} ∧
    buchstabPrefix ∅ primes.toFinset 29={5,7,11,13,17,19,23} ∧
    buchstabPrefix ∅ primes.toFinset 31={5,7,11,13,17,19,23,29} ∧
    buchstabPrefix ∅ primes.toFinset 37={5,7,11,13,17,19,23,29,31} ∧
    buchstabPrefix ∅ primes.toFinset 41={5,7,11,13,17,19,23,29,31,37} ∧
    buchstabPrefix ∅ primes.toFinset 43={5,7,11,13,17,19,23,29,31,37,41} := by
  norm_num [buchstabPrefix,primes,Finset.filter_insert,Finset.filter_singleton]

theorem density_exact : sieveDensity primes.toFinset=(3444525/21553277 : ℝ) := by
  norm_num [sieveDensity,primes]

theorem prefix17_truncated : Wq 17<(primeProduct (buchstabPrefix ∅ primes.toFinset 17) : ℝ) := by
  rw [W_values.2.2.2.2.1,prefix_values.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix17_normalized : normalizedJ ({5,7,11,13} : Finset ℕ) 4895=(4989/5005 : ℝ) := by
  have h : rationalNormalizedJ ({5,7,11,13} : Finset ℕ) 4895=(4989/5005 : ℚ) := by decide +kernel
  have hr := normalizedJ_eq_of_rational h
  norm_num at hr ⊢
  exact hr

theorem prefix19_truncated : Wq 19<(primeProduct (buchstabPrefix ∅ primes.toFinset 19) : ℝ) := by
  rw [W_values.2.2.2.2.2.1,prefix_values.2.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix19_normalized : normalizedJ ({5,7,11,13,17} : Finset ℕ) 4630=(16873/17017 : ℝ) := by
  have h : rationalNormalizedJ ({5,7,11,13,17} : Finset ℕ) 4630=(16873/17017 : ℚ) := by decide +kernel
  have hr := normalizedJ_eq_of_rational h
  norm_num at hr ⊢
  exact hr

theorem prefix23_truncated : Wq 23<(primeProduct (buchstabPrefix ∅ primes.toFinset 23) : ℝ) := by
  rw [W_values.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix23_normalized : normalizedJ ({5,7,11,13,17,19} : Finset ℕ) 4208=(1591831/1616615 : ℝ) := by
  have h : rationalNormalizedJ ({5,7,11,13,17,19} : Finset ℕ) 4208=(1591831/1616615 : ℚ) := by decide +kernel
  have hr := normalizedJ_eq_of_rational h
  norm_num at hr ⊢
  exact hr

theorem prefix29_truncated : Wq 29<(primeProduct (buchstabPrefix ∅ primes.toFinset 29) : ℝ) := by
  rw [W_values.2.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix29_normalized : normalizedJ ({5,7,11,13,17,19,23} : Finset ℕ) 3748=(3293523/3380195 : ℝ) := by
  have h : rationalNormalizedJ ({5,7,11,13,17,19,23} : Finset ℕ) 3748=(3293523/3380195 : ℚ) := by decide +kernel
  have hr := normalizedJ_eq_of_rational h
  norm_num at hr ⊢
  exact hr

theorem prefix31_truncated : Wq 31<(primeProduct (buchstabPrefix ∅ primes.toFinset 31) : ℝ) := by
  rw [W_values.2.2.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix31_normalized : normalizedJ ({5,7,11,13,17,19,23,29} : Finset ℕ) 3625=(1038592413/1078282205 : ℝ) := by
  have h : rationalNormalizedJ ({5,7,11,13,17,19,23,29} : Finset ℕ) 3625=(1038592413/1078282205 : ℚ) := by decide +kernel
  have hr := normalizedJ_eq_of_rational h
  norm_num at hr ⊢
  exact hr

theorem prefix37_truncated : Wq 37<(primeProduct (buchstabPrefix ∅ primes.toFinset 37) : ℝ) := by
  rw [W_values.2.2.2.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix37_normalized : normalizedJ ({5,7,11,13,17,19,23,29,31} : Finset ℕ) 3318=(31656468339/33426748355 : ℝ) := by
  have h : rationalNormalizedJ ({5,7,11,13,17,19,23,29,31} : Finset ℕ) 3318=(31656468339/33426748355 : ℚ) := by decide +kernel
  have hr := normalizedJ_eq_of_rational h
  norm_num at hr ⊢
  exact hr

theorem prefix41_truncated : Wq 41<(primeProduct (buchstabPrefix ∅ primes.toFinset 41) : ℝ) := by
  rw [W_values.2.2.2.2.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix41_normalized : normalizedJ ({5,7,11,13,17,19,23,29,31,37} : Finset ℕ) 3152=(230577528915/247357937827 : ℝ) := by
  have h : rationalNormalizedJ ({5,7,11,13,17,19,23,29,31,37} : Finset ℕ) 3152=(230577528915/247357937827 : ℚ) := by decide +kernel
  have hr := normalizedJ_eq_of_rational h
  norm_num at hr ⊢
  exact hr

theorem prefix43_truncated : Wq 43<(primeProduct (buchstabPrefix ∅ primes.toFinset 43) : ℝ) := by
  rw [W_values.2.2.2.2.2.2.2.2.2.2.2,prefix_values.2.2.2.2.2.2.2.2.2.2.2]
  norm_num [primeProduct]

theorem prefix43_normalized : normalizedJ ({5,7,11,13,17,19,23,29,31,37,41} : Finset ℕ) 3077=(9293622437907/10141675450907 : ℝ) := by
  have h : rationalNormalizedJ ({5,7,11,13,17,19,23,29,31,37,41} : Finset ℕ) 3077=(9293622437907/10141675450907 : ℚ) := by decide +kernel
  have hr := normalizedJ_eq_of_rational h
  norm_num at hr ⊢
  exact hr

theorem prefix_normalized_values :
    normalizedJ (buchstabPrefix ∅ primes.toFinset 5) (Wq 5)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 7) (Wq 7)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 11) (Wq 11)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 13) (Wq 13)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 17) (Wq 17)=(4989/5005 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 19) (Wq 19)=(16873/17017 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 23) (Wq 23)=(1591831/1616615 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 29) (Wq 29)=(3293523/3380195 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 31) (Wq 31)=(1038592413/1078282205 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 37) (Wq 37)=(31656468339/33426748355 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 41) (Wq 41)=(230577528915/247357937827 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 43) (Wq 43)=(9293622437907/10141675450907 : ℝ) := by
  rw [prefix_values.1,prefix_values.2.1,prefix_values.2.2.1,prefix_values.2.2.2.1,prefix_values.2.2.2.2.1,prefix_values.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.2.2.2.2,
    W_values.1,W_values.2.1,W_values.2.2.1,W_values.2.2.2.1,W_values.2.2.2.2.1,W_values.2.2.2.2.2.1,W_values.2.2.2.2.2.2.1,W_values.2.2.2.2.2.2.2.1,W_values.2.2.2.2.2.2.2.2.1,W_values.2.2.2.2.2.2.2.2.2.1,W_values.2.2.2.2.2.2.2.2.2.2.1,W_values.2.2.2.2.2.2.2.2.2.2.2]
  refine ⟨?_,?_,?_,?_, prefix17_normalized,prefix19_normalized,prefix23_normalized,prefix29_normalized,prefix31_normalized,prefix37_normalized,prefix41_normalized,prefix43_normalized⟩
  · exact normalized_full_product (by simp) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])

theorem baseline_loss_exact : buchstabBaselineLoss ∅ primes.toFinset Wq=(2138409244173672907445727159169278416245898773862755979722736828048/99249637559113569143334067155835536735771433953775557946789340454075 : ℝ) := by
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
  have h31 := prefix_normalized_values.2.2.2.2.2.2.2.2.1
  rw [prefix_values.2.2.2.2.2.2.2.2.1] at h31
  have h37 := prefix_normalized_values.2.2.2.2.2.2.2.2.2.1
  rw [prefix_values.2.2.2.2.2.2.2.2.2.1] at h37
  have h41 := prefix_normalized_values.2.2.2.2.2.2.2.2.2.2.1
  rw [prefix_values.2.2.2.2.2.2.2.2.2.2.1] at h41
  have h43 := prefix_normalized_values.2.2.2.2.2.2.2.2.2.2.2
  rw [prefix_values.2.2.2.2.2.2.2.2.2.2.2] at h43
  simp only [buchstabBaselineLoss,Finset.empty_union]
  simp only [primes,List.toFinset_cons,List.toFinset_nil] at h5 h7 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 ⊢
  norm_num [h5,h7,h11,h13,h17,h19,h23,h29,h31,h37,h41,h43,buchstabPrefix,Finset.filter_insert,Finset.filter_singleton,sieveDensity]

theorem baseline_loss_positive : 0<buchstabBaselineLoss ∅ primes.toFinset Wq := by
  rw [baseline_loss_exact]
  norm_num

theorem main_loss_normalized_upper (M : ℕ) :
    buchstabMainLoss M ∅ primes.toFinset Wq≤goldbachDensity M primes.toFinset*(2138409244173672907445727159169278416245898773862755979722736828048/99249637559113569143334067155835536735771433953775557946789340454075 : ℝ) := by
  have h := buchstabMainLoss_le_baseline M (P:=∅) (Q:=primes.toFinset)
    (by simpa using primes_valid) Wq (fun q _ => by
      change (1 : ℝ)≤(level DFixed.toNat (10^15) q : ℝ)
      exact_mod_cast level_ge_one DFixed.toNat (10^15) q)
  simpa only [Finset.empty_union,baseline_loss_exact] using h

end Rung9
end SourcePower
end Goldbach

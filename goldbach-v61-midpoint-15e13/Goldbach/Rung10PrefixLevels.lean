import Goldbach.Rung10SourceEndpoints
import Goldbach.RationalNormalizedJ

/-! Actual eleventh-stage levels and eight truncated source prefixes. -/
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung10
open ArithmeticSupports SelbergCounting LogGridDP LogDP

def Wq (q : ℕ) : ℝ := (level DFixed.toNat (10^15) q : ℝ)

theorem source_levels : level DFixed.toNat (10^15) 5=14471 ∧
    level DFixed.toNat (10^15) 7=12230 ∧
    level DFixed.toNat (10^15) 11=9756 ∧
    level DFixed.toNat (10^15) 13=8974 ∧
    level DFixed.toNat (10^15) 17=7848 ∧
    level DFixed.toNat (10^15) 19=7423 ∧
    level DFixed.toNat (10^15) 23=6747 ∧
    level DFixed.toNat (10^15) 29=6008 ∧
    level DFixed.toNat (10^15) 31=5811 ∧
    level DFixed.toNat (10^15) 37=5319 ∧
    level DFixed.toNat (10^15) 41=5053 ∧
    level DFixed.toNat (10^15) 43=4934 ∧
    level DFixed.toNat (10^15) 47=4720 ∧
    globalLevel DFixed.toNat (10^15)=14471 := by
  rw [fixed_endpoints.2.1]
  change level 1047128548050898413201056 (10^15) 5=14471 ∧
    level 1047128548050898413201056 (10^15) 7=12230 ∧
    level 1047128548050898413201056 (10^15) 11=9756 ∧
    level 1047128548050898413201056 (10^15) 13=8974 ∧
    level 1047128548050898413201056 (10^15) 17=7848 ∧
    level 1047128548050898413201056 (10^15) 19=7423 ∧
    level 1047128548050898413201056 (10^15) 23=6747 ∧
    level 1047128548050898413201056 (10^15) 29=6008 ∧
    level 1047128548050898413201056 (10^15) 31=5811 ∧
    level 1047128548050898413201056 (10^15) 37=5319 ∧
    level 1047128548050898413201056 (10^15) 41=5053 ∧
    level 1047128548050898413201056 (10^15) 43=4934 ∧
    level 1047128548050898413201056 (10^15) 47=4720 ∧
    globalLevel 1047128548050898413201056 (10^15)=14471
  have h5 : Nat.sqrt (1047128548050898413201056/(5*10^15))=14471 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h7 : Nat.sqrt (1047128548050898413201056/(7*10^15))=12230 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h11 : Nat.sqrt (1047128548050898413201056/(11*10^15))=9756 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h13 : Nat.sqrt (1047128548050898413201056/(13*10^15))=8974 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h17 : Nat.sqrt (1047128548050898413201056/(17*10^15))=7848 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h19 : Nat.sqrt (1047128548050898413201056/(19*10^15))=7423 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h23 : Nat.sqrt (1047128548050898413201056/(23*10^15))=6747 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h29 : Nat.sqrt (1047128548050898413201056/(29*10^15))=6008 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h31 : Nat.sqrt (1047128548050898413201056/(31*10^15))=5811 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h37 : Nat.sqrt (1047128548050898413201056/(37*10^15))=5319 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h41 : Nat.sqrt (1047128548050898413201056/(41*10^15))=5053 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h43 : Nat.sqrt (1047128548050898413201056/(43*10^15))=4934 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h47 : Nat.sqrt (1047128548050898413201056/(47*10^15))=4720 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  simp only [level,globalLevel,h5,h7,h11,h13,h17,h19,h23,h29,h31,h37,h41,h43,h47]
  decide +kernel

theorem source_levels_bounded {q : ℕ} (hq : 5≤q) :
    1≤level DFixed.toNat (10^15) q ∧ level DFixed.toNat (10^15) q≤14471 := by
  refine ⟨level_ge_one _ _ _,?_⟩
  have h := level_le_global DFixed.toNat (by norm_num : 0<(10^15 : ℕ)) hq
  rwa [source_levels.2.2.2.2.2.2.2.2.2.2.2.2.2] at h

theorem W_values : Wq 5=14471 ∧ Wq 7=12230 ∧ Wq 11=9756 ∧ Wq 13=8974 ∧ Wq 17=7848 ∧ Wq 19=7423 ∧ Wq 23=6747 ∧ Wq 29=6008 ∧ Wq 31=5811 ∧ Wq 37=5319 ∧ Wq 41=5053 ∧ Wq 43=4934 ∧ Wq 47=4720 := by
  simp only [Wq,source_levels.1,source_levels.2.1,source_levels.2.2.1,source_levels.2.2.2.1,source_levels.2.2.2.2.1,source_levels.2.2.2.2.2.1,source_levels.2.2.2.2.2.2.1,source_levels.2.2.2.2.2.2.2.1,source_levels.2.2.2.2.2.2.2.2.1,source_levels.2.2.2.2.2.2.2.2.2.1,source_levels.2.2.2.2.2.2.2.2.2.2.1,source_levels.2.2.2.2.2.2.2.2.2.2.2.1,source_levels.2.2.2.2.2.2.2.2.2.2.2.2.1]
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
    buchstabPrefix ∅ primes.toFinset 43={5,7,11,13,17,19,23,29,31,37,41} ∧
    buchstabPrefix ∅ primes.toFinset 47={5,7,11,13,17,19,23,29,31,37,41,43} := by
  decide +kernel

theorem density_exact : sieveDensity primes.toFinset=(155003625/1013004019 : ℝ) := by
  norm_num [sieveDensity,primes]

theorem prefix19_truncated : Wq 19<(primeProduct (buchstabPrefix ∅ primes.toFinset 19) : ℝ) := by
  rw [W_values.2.2.2.2.2.1,prefix_values.2.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix19_normalized : normalizedJ ({5,7,11,13,17} : Finset ℕ) 7423=(84781/85085 : ℝ) := by
  have h : rationalNormalizedJ ({5,7,11,13,17} : Finset ℕ) 7423=(84781/85085 : ℚ) := by decide +kernel
  have hr := normalizedJ_eq_of_rational h
  norm_num at hr ⊢
  exact hr

theorem prefix23_truncated : Wq 23<(primeProduct (buchstabPrefix ∅ primes.toFinset 23) : ℝ) := by
  rw [W_values.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix23_normalized : normalizedJ ({5,7,11,13,17,19} : Finset ℕ) 6747=(1598903/1616615 : ℝ) := by
  have h : rationalNormalizedJ ({5,7,11,13,17,19} : Finset ℕ) 6747=(1598903/1616615 : ℚ) := by decide +kernel
  have hr := normalizedJ_eq_of_rational h
  norm_num at hr ⊢
  exact hr

theorem prefix29_truncated : Wq 29<(primeProduct (buchstabPrefix ∅ primes.toFinset 29) : ℝ) := by
  rw [W_values.2.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix29_normalized : normalizedJ ({5,7,11,13,17,19,23} : Finset ℕ) 6008=(36413913/37182145 : ℝ) := by
  have h : rationalNormalizedJ ({5,7,11,13,17,19,23} : Finset ℕ) 6008=(36413913/37182145 : ℚ) := by decide +kernel
  have hr := normalizedJ_eq_of_rational h
  norm_num at hr ⊢
  exact hr

theorem prefix31_truncated : Wq 31<(primeProduct (buchstabPrefix ∅ primes.toFinset 31) : ℝ) := by
  rw [W_values.2.2.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix31_normalized : normalizedJ ({5,7,11,13,17,19,23,29} : Finset ℕ) 5811=(1046059893/1078282205 : ℝ) := by
  have h : rationalNormalizedJ ({5,7,11,13,17,19,23,29} : Finset ℕ) 5811=(1046059893/1078282205 : ℚ) := by decide +kernel
  have hr := normalizedJ_eq_of_rational h
  norm_num at hr ⊢
  exact hr

theorem prefix37_truncated : Wq 37<(primeProduct (buchstabPrefix ∅ primes.toFinset 37) : ℝ) := by
  rw [W_values.2.2.2.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix37_normalized : normalizedJ ({5,7,11,13,17,19,23,29,31} : Finset ℕ) 5319=(32047551891/33426748355 : ℝ) := by
  have h : rationalNormalizedJ ({5,7,11,13,17,19,23,29,31} : Finset ℕ) 5319=(32047551891/33426748355 : ℚ) := by decide +kernel
  have hr := normalizedJ_eq_of_rational h
  norm_num at hr ⊢
  exact hr

theorem prefix41_truncated : Wq 41<(primeProduct (buchstabPrefix ∅ primes.toFinset 41) : ℝ) := by
  rw [W_values.2.2.2.2.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix41_normalized : normalizedJ ({5,7,11,13,17,19,23,29,31,37} : Finset ℕ) 5053=(40373595459/42647920315 : ℝ) := by
  have h : rationalNormalizedJ ({5,7,11,13,17,19,23,29,31,37} : Finset ℕ) 5053=(40373595459/42647920315 : ℚ) := by decide +kernel
  have hr := normalizedJ_eq_of_rational h
  norm_num at hr ⊢
  exact hr

theorem prefix43_truncated : Wq 43<(primeProduct (buchstabPrefix ∅ primes.toFinset 43) : ℝ) := by
  rw [W_values.2.2.2.2.2.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix43_normalized : normalizedJ ({5,7,11,13,17,19,23,29,31,37,41} : Finset ℕ) 4934=(47291586392439/50708377254535 : ℝ) := by
  have h : rationalNormalizedJ ({5,7,11,13,17,19,23,29,31,37,41} : Finset ℕ) 4934=(47291586392439/50708377254535 : ℚ) := by decide +kernel
  have hr := normalizedJ_eq_of_rational h
  norm_num at hr ⊢
  exact hr

theorem prefix47_truncated : Wq 47<(primeProduct (buchstabPrefix ∅ primes.toFinset 47) : ℝ) := by
  rw [W_values.2.2.2.2.2.2.2.2.2.2.2.2,prefix_values.2.2.2.2.2.2.2.2.2.2.2.2]
  norm_num [primeProduct]

theorem prefix47_normalized : normalizedJ ({5,7,11,13,17,19,23,29,31,37,41,43} : Finset ℕ) 4720=(105424122355911/114761064312895 : ℝ) := by
  have h : rationalNormalizedJ ({5,7,11,13,17,19,23,29,31,37,41,43} : Finset ℕ) 4720=(105424122355911/114761064312895 : ℚ) := by decide +kernel
  have hr := normalizedJ_eq_of_rational h
  norm_num at hr ⊢
  exact hr

theorem prefix_normalized_values :
    normalizedJ (buchstabPrefix ∅ primes.toFinset 5) (Wq 5)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 7) (Wq 7)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 11) (Wq 11)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 13) (Wq 13)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 17) (Wq 17)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 19) (Wq 19)=(84781/85085 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 23) (Wq 23)=(1598903/1616615 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 29) (Wq 29)=(36413913/37182145 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 31) (Wq 31)=(1046059893/1078282205 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 37) (Wq 37)=(32047551891/33426748355 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 41) (Wq 41)=(40373595459/42647920315 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 43) (Wq 43)=(47291586392439/50708377254535 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 47) (Wq 47)=(105424122355911/114761064312895 : ℝ) := by
  rw [prefix_values.1,prefix_values.2.1,prefix_values.2.2.1,prefix_values.2.2.2.1,prefix_values.2.2.2.2.1,prefix_values.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2.2.2.2.2.2,
    W_values.1,W_values.2.1,W_values.2.2.1,W_values.2.2.2.1,W_values.2.2.2.2.1,W_values.2.2.2.2.2.1,W_values.2.2.2.2.2.2.1,W_values.2.2.2.2.2.2.2.1,W_values.2.2.2.2.2.2.2.2.1,W_values.2.2.2.2.2.2.2.2.2.1,W_values.2.2.2.2.2.2.2.2.2.2.1,W_values.2.2.2.2.2.2.2.2.2.2.2.1,W_values.2.2.2.2.2.2.2.2.2.2.2.2]
  refine ⟨?_,?_,?_,?_,?_, prefix19_normalized,prefix23_normalized,prefix29_normalized,prefix31_normalized,prefix37_normalized,prefix41_normalized,prefix43_normalized,prefix47_normalized⟩
  · exact normalized_full_product (by simp) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])

theorem baseline_loss_exact : buchstabBaselineLoss ∅ primes.toFinset Wq=(299655939022645574020775593215982983681065846257374660019207576290042468964384/14722376416606575884442753301571430023816955856124110807407506446797671005381425 : ℝ) := by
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
  have h43 := prefix_normalized_values.2.2.2.2.2.2.2.2.2.2.2.1
  rw [prefix_values.2.2.2.2.2.2.2.2.2.2.2.1] at h43
  have h47 := prefix_normalized_values.2.2.2.2.2.2.2.2.2.2.2.2
  rw [prefix_values.2.2.2.2.2.2.2.2.2.2.2.2] at h47
  simp only [buchstabBaselineLoss,Finset.empty_union]
  simp only [primes,List.toFinset_cons,List.toFinset_nil] at h5 h7 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 h47 ⊢
  norm_num [h5,h7,h11,h13,h17,h19,h23,h29,h31,h37,h41,h43,h47,buchstabPrefix,Finset.filter_insert,Finset.filter_singleton,sieveDensity]

theorem baseline_loss_positive : 0<buchstabBaselineLoss ∅ primes.toFinset Wq := by
  rw [baseline_loss_exact]
  norm_num

theorem main_loss_normalized_upper (M : ℕ) :
    buchstabMainLoss M ∅ primes.toFinset Wq≤goldbachDensity M primes.toFinset*(299655939022645574020775593215982983681065846257374660019207576290042468964384/14722376416606575884442753301571430023816955856124110807407506446797671005381425 : ℝ) := by
  have h := buchstabMainLoss_le_baseline M (P:=∅) (Q:=primes.toFinset)
    (by simpa using primes_valid) Wq (fun q _ => by
      change (1 : ℝ)≤(level DFixed.toNat (10^15) q : ℝ)
      exact_mod_cast level_ge_one DFixed.toNat (10^15) q)
  simpa only [Finset.empty_union,baseline_loss_exact] using h

end Rung10
end SourcePower
end Goldbach

import Goldbach.Rung6SourceEndpoints
import Goldbach.Rung5JointCount

/-! Actual seventh-stage levels and three truncated source prefixes. -/
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung6
open ArithmeticSupports SelbergCounting LogGridDP LogDP

def Wq (q : ℕ) : ℝ := (level DFixed.toNat (10^15) q : ℝ)

theorem source_levels : level DFixed.toNat (10^15) 5=2190 ∧
    level DFixed.toNat (10^15) 7=1851 ∧
    level DFixed.toNat (10^15) 11=1476 ∧
    level DFixed.toNat (10^15) 13=1358 ∧
    level DFixed.toNat (10^15) 17=1187 ∧
    level DFixed.toNat (10^15) 19=1123 ∧
    level DFixed.toNat (10^15) 23=1021 ∧
    globalLevel DFixed.toNat (10^15)=2190 := by
  rw [fixed_endpoints.2.1]
  change level 23988329190194901101614 (10^15) 5=2190 ∧
    level 23988329190194901101614 (10^15) 7=1851 ∧
    level 23988329190194901101614 (10^15) 11=1476 ∧
    level 23988329190194901101614 (10^15) 13=1358 ∧
    level 23988329190194901101614 (10^15) 17=1187 ∧
    level 23988329190194901101614 (10^15) 19=1123 ∧
    level 23988329190194901101614 (10^15) 23=1021 ∧
    globalLevel 23988329190194901101614 (10^15)=2190
  have h5 : Nat.sqrt (23988329190194901101614/(5*10^15))=2190 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h7 : Nat.sqrt (23988329190194901101614/(7*10^15))=1851 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h11 : Nat.sqrt (23988329190194901101614/(11*10^15))=1476 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h13 : Nat.sqrt (23988329190194901101614/(13*10^15))=1358 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h17 : Nat.sqrt (23988329190194901101614/(17*10^15))=1187 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h19 : Nat.sqrt (23988329190194901101614/(19*10^15))=1123 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h23 : Nat.sqrt (23988329190194901101614/(23*10^15))=1021 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  simp only [level,globalLevel,h5,h7,h11,h13,h17,h19,h23]
  decide +kernel

theorem source_levels_bounded {q : ℕ} (hq : 5≤q) :
    1≤level DFixed.toNat (10^15) q ∧ level DFixed.toNat (10^15) q≤2190 := by
  refine ⟨level_ge_one _ _ _,?_⟩
  have h := level_le_global DFixed.toNat (by norm_num : 0<(10^15 : ℕ)) hq
  rwa [source_levels.2.2.2.2.2.2.2] at h

theorem W_values : Wq 5=2190 ∧ Wq 7=1851 ∧ Wq 11=1476 ∧ Wq 13=1358 ∧ Wq 17=1187 ∧ Wq 19=1123 ∧ Wq 23=1021 := by
  simp only [Wq,source_levels.1,source_levels.2.1,source_levels.2.2.1,source_levels.2.2.2.1,source_levels.2.2.2.2.1,source_levels.2.2.2.2.2.1,source_levels.2.2.2.2.2.2.1]
  norm_num

theorem prefix_values : buchstabPrefix ∅ primes.toFinset 5=∅ ∧
    buchstabPrefix ∅ primes.toFinset 7={5} ∧
    buchstabPrefix ∅ primes.toFinset 11={5,7} ∧
    buchstabPrefix ∅ primes.toFinset 13={5,7,11} ∧
    buchstabPrefix ∅ primes.toFinset 17={5,7,11,13} ∧
    buchstabPrefix ∅ primes.toFinset 19={5,7,11,13,17} ∧
    buchstabPrefix ∅ primes.toFinset 23={5,7,11,13,17,19} := by
  norm_num [buchstabPrefix,primes,Finset.filter_insert,Finset.filter_singleton]

theorem density_exact : sieveDensity primes.toFinset=(1215/5681 : ℝ) := by
  norm_num [sieveDensity,primes]

theorem prefix17_truncated : Wq 17<(primeProduct (buchstabPrefix ∅ primes.toFinset 17) : ℝ) := by
  rw [W_values.2.2.2.2.1,prefix_values.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix17_normalized : normalizedJ ({5,7,11,13} : Finset ℕ) 1187=(4989/5005 : ℝ) := by
  have hs : ({5,7,11,13} : Finset ℕ).powerset=
      {∅,{5},{7},{11},{13},{5,7},{5,11},{5,13},{7,11},{7,13},{11,13},{5,7,11},{5,7,13},{5,11,13},{7,11,13},{5,7,11,13}} := by decide +kernel
  rw [normalizedJ,supportSum,hs]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [sieveDensity,jWeight]

theorem prefix19_truncated : Wq 19<(primeProduct (buchstabPrefix ∅ primes.toFinset 19) : ℝ) := by
  rw [W_values.2.2.2.2.2.1,prefix_values.2.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix19_normalized : normalizedJ ({5,7,11,13,17} : Finset ℕ) 1123=(1523/1547 : ℝ) := by
  have hs : ({5,7,11,13,17} : Finset ℕ).powerset=
      {∅,{5},{7},{11},{13},{17},{5,7},{5,11},{5,13},{5,17},{7,11},{7,13},{7,17},{11,13},{11,17},{13,17},{5,7,11},{5,7,13},{5,7,17},{5,11,13},{5,11,17},{5,13,17},{7,11,13},{7,11,17},{7,13,17},{11,13,17},{5,7,11,13},{5,7,11,17},{5,7,13,17},{5,11,13,17},{7,11,13,17},{5,7,11,13,17}} := by decide +kernel
  rw [normalizedJ,supportSum,hs]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [sieveDensity,jWeight]

theorem prefix23_truncated : Wq 23<(primeProduct (buchstabPrefix ∅ primes.toFinset 23) : ℝ) := by
  rw [W_values.2.2.2.2.2.2,prefix_values.2.2.2.2.2.2]
  norm_num [primeProduct]

theorem prefix23_normalized : normalizedJ ({5,7,11,13,17,19} : Finset ℕ) 1021=(4015/4199 : ℝ) := by
  have hs : ({5,7,11,13,17,19} : Finset ℕ).powerset=
      {∅,{5},{7},{11},{13},{17},{19},{5,7},{5,11},{5,13},{5,17},{5,19},{7,11},{7,13},{7,17},{7,19},{11,13},{11,17},{11,19},{13,17},{13,19},{17,19},{5,7,11},{5,7,13},{5,7,17},{5,7,19},{5,11,13},{5,11,17},{5,11,19},{5,13,17},{5,13,19},{5,17,19},{7,11,13},{7,11,17},{7,11,19},{7,13,17},{7,13,19},{7,17,19},{11,13,17},{11,13,19},{11,17,19},{13,17,19},{5,7,11,13},{5,7,11,17},{5,7,11,19},{5,7,13,17},{5,7,13,19},{5,7,17,19},{5,11,13,17},{5,11,13,19},{5,11,17,19},{5,13,17,19},{7,11,13,17},{7,11,13,19},{7,11,17,19},{7,13,17,19},{11,13,17,19},{5,7,11,13,17},{5,7,11,13,19},{5,7,11,17,19},{5,7,13,17,19},{5,11,13,17,19},{7,11,13,17,19},{5,7,11,13,17,19}} := by decide +kernel
  rw [normalizedJ,supportSum,hs]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [sieveDensity,jWeight]

theorem prefix_normalized_values :
    normalizedJ (buchstabPrefix ∅ primes.toFinset 5) (Wq 5)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 7) (Wq 7)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 11) (Wq 11)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 13) (Wq 13)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 17) (Wq 17)=(4989/5005 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 19) (Wq 19)=(1523/1547 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 23) (Wq 23)=(4015/4199 : ℝ) := by
  rw [prefix_values.1,prefix_values.2.1,prefix_values.2.2.1,prefix_values.2.2.2.1,prefix_values.2.2.2.2.1,prefix_values.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2,
    W_values.1,W_values.2.1,W_values.2.2.1,W_values.2.2.2.1,W_values.2.2.2.2.1,W_values.2.2.2.2.2.1,W_values.2.2.2.2.2.2]
  refine ⟨?_,?_,?_,?_, prefix17_normalized,prefix19_normalized,prefix23_normalized⟩
  · exact normalized_full_product (by simp) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])

theorem baseline_loss_exact : buchstabBaselineLoss ∅ primes.toFinset Wq=(32292574816/4667565140865 : ℝ) := by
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
  have h23 := prefix_normalized_values.2.2.2.2.2.2
  rw [prefix_values.2.2.2.2.2.2] at h23
  simp only [buchstabBaselineLoss,Finset.empty_union]
  simp only [primes,List.toFinset_cons,List.toFinset_nil] at h5 h7 h11 h13 h17 h19 h23 ⊢
  norm_num [h5,h7,h11,h13,h17,h19,h23,buchstabPrefix,Finset.filter_insert,Finset.filter_singleton,sieveDensity]

theorem baseline_loss_positive : 0<buchstabBaselineLoss ∅ primes.toFinset Wq := by
  rw [baseline_loss_exact]
  norm_num

theorem main_loss_normalized_upper (M : ℕ) :
    buchstabMainLoss M ∅ primes.toFinset Wq≤goldbachDensity M primes.toFinset*(32292574816/4667565140865 : ℝ) := by
  have h := buchstabMainLoss_le_baseline M (P:=∅) (Q:=primes.toFinset)
    (by simpa using primes_valid) Wq (fun q _ => by
      change (1 : ℝ)≤(level DFixed.toNat (10^15) q : ℝ)
      exact_mod_cast level_ge_one DFixed.toNat (10^15) q)
  simpa only [Finset.empty_union,baseline_loss_exact] using h

end Rung6
end SourcePower
end Goldbach

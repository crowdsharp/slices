import Goldbach.Rung5SourceEndpoints
import Goldbach.Rung4JointCount

/-! Actual sixth-stage levels and three truncated source prefixes. -/
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung5
open ArithmeticSupports SelbergCounting LogGridDP LogDP

def Wq (q : ℕ) : ℝ := (level DFixed.toNat (10^15) q : ℝ)

theorem source_levels : level DFixed.toNat (10^15) 5=923 ∧
    level DFixed.toNat (10^15) 7=780 ∧
    level DFixed.toNat (10^15) 11=622 ∧
    level DFixed.toNat (10^15) 13=572 ∧
    level DFixed.toNat (10^15) 17=500 ∧
    level DFixed.toNat (10^15) 19=473 ∧
    level DFixed.toNat (10^15) 23=430 ∧
    globalLevel DFixed.toNat (10^15)=923 := by
  rw [fixed_endpoints.2.1]
  change level 4265795188015922804645 (10^15) 5=923 ∧
    level 4265795188015922804645 (10^15) 7=780 ∧
    level 4265795188015922804645 (10^15) 11=622 ∧
    level 4265795188015922804645 (10^15) 13=572 ∧
    level 4265795188015922804645 (10^15) 17=500 ∧
    level 4265795188015922804645 (10^15) 19=473 ∧
    level 4265795188015922804645 (10^15) 23=430 ∧
    globalLevel 4265795188015922804645 (10^15)=923
  have h5 : Nat.sqrt (4265795188015922804645/(5*10^15))=923 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h7 : Nat.sqrt (4265795188015922804645/(7*10^15))=780 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h11 : Nat.sqrt (4265795188015922804645/(11*10^15))=622 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h13 : Nat.sqrt (4265795188015922804645/(13*10^15))=572 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h17 : Nat.sqrt (4265795188015922804645/(17*10^15))=500 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h19 : Nat.sqrt (4265795188015922804645/(19*10^15))=473 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h23 : Nat.sqrt (4265795188015922804645/(23*10^15))=430 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  simp only [level,globalLevel,h5,h7,h11,h13,h17,h19,h23]
  decide +kernel

theorem source_levels_bounded {q : ℕ} (hq : 5≤q) :
    1≤level DFixed.toNat (10^15) q ∧ level DFixed.toNat (10^15) q≤923 := by
  refine ⟨level_ge_one _ _ _,?_⟩
  have h := level_le_global DFixed.toNat (by norm_num : 0<(10^15 : ℕ)) hq
  rwa [source_levels.2.2.2.2.2.2.2] at h

theorem W_values : Wq 5=923 ∧ Wq 7=780 ∧ Wq 11=622 ∧ Wq 13=572 ∧ Wq 17=500 ∧ Wq 19=473 ∧ Wq 23=430 := by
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

theorem prefix17_normalized : normalizedJ ({5,7,11,13} : Finset ℕ) 500=(985/1001 : ℝ) := by
  have hs : ({5,7,11,13} : Finset ℕ).powerset=
      {∅,{5},{7},{11},{13},{5,7},{5,11},{5,13},{7,11},{7,13},{11,13},{5,7,11},{5,7,13},{5,11,13},{7,11,13},{5,7,11,13}} := by decide +kernel
  rw [normalizedJ,supportSum,hs]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [sieveDensity,jWeight]

theorem prefix19_truncated : Wq 19<(primeProduct (buchstabPrefix ∅ primes.toFinset 19) : ℝ) := by
  rw [W_values.2.2.2.2.2.1,prefix_values.2.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix19_normalized : normalizedJ ({5,7,11,13,17} : Finset ℕ) 473=(7383/7735 : ℝ) := by
  have hs : ({5,7,11,13,17} : Finset ℕ).powerset=
      {∅,{5},{7},{11},{13},{17},{5,7},{5,11},{5,13},{5,17},{7,11},{7,13},{7,17},{11,13},{11,17},{13,17},{5,7,11},{5,7,13},{5,7,17},{5,11,13},{5,11,17},{5,13,17},{7,11,13},{7,11,17},{7,13,17},{11,13,17},{5,7,11,13},{5,7,11,17},{5,7,13,17},{5,11,13,17},{7,11,13,17},{5,7,11,13,17}} := by decide +kernel
  rw [normalizedJ,supportSum,hs]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [sieveDensity,jWeight]

theorem prefix23_truncated : Wq 23<(primeProduct (buchstabPrefix ∅ primes.toFinset 23) : ℝ) := by
  rw [W_values.2.2.2.2.2.2,prefix_values.2.2.2.2.2.2]
  norm_num [primeProduct]

theorem prefix23_normalized : normalizedJ ({5,7,11,13,17,19} : Finset ℕ) 430=(1478271/1616615 : ℝ) := by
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
    normalizedJ (buchstabPrefix ∅ primes.toFinset 17) (Wq 17)=(985/1001 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 19) (Wq 19)=(7383/7735 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 23) (Wq 23)=(1478271/1616615 : ℝ) := by
  rw [prefix_values.1,prefix_values.2.1,prefix_values.2.2.1,prefix_values.2.2.2.1,prefix_values.2.2.2.2.1,prefix_values.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2,
    W_values.1,W_values.2.1,W_values.2.2.1,W_values.2.2.2.1,W_values.2.2.2.2.1,W_values.2.2.2.2.2.1,W_values.2.2.2.2.2.2]
  refine ⟨?_,?_,?_,?_, prefix17_normalized,prefix19_normalized,prefix23_normalized⟩
  · exact normalized_full_product (by simp) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])

theorem baseline_loss_exact : buchstabBaselineLoss ∅ primes.toFinset Wq=(4924523656016/278107234100325 : ℝ) := by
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
    buchstabMainLoss M ∅ primes.toFinset Wq≤goldbachDensity M primes.toFinset*(4924523656016/278107234100325 : ℝ) := by
  have h := buchstabMainLoss_le_baseline M (P:=∅) (Q:=primes.toFinset)
    (by simpa using primes_valid) Wq (fun q _ => by
      change (1 : ℝ)≤(level DFixed.toNat (10^15) q : ℝ)
      exact_mod_cast level_ge_one DFixed.toNat (10^15) q)
  simpa only [Finset.empty_union,baseline_loss_exact] using h

end Rung5
end SourcePower
end Goldbach

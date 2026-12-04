import Goldbach.Rung7SourceEndpoints
import Goldbach.Rung6JointCount

/-! Actual eighth-stage levels and four truncated source prefixes. -/
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung7
open ArithmeticSupports SelbergCounting LogGridDP LogDP

def Wq (q : ℕ) : ℝ := (level DFixed.toNat (10^15) q : ℝ)

theorem source_levels : level DFixed.toNat (10^15) 5=3511 ∧
    level DFixed.toNat (10^15) 7=2967 ∧
    level DFixed.toNat (10^15) 11=2367 ∧
    level DFixed.toNat (10^15) 13=2177 ∧
    level DFixed.toNat (10^15) 17=1904 ∧
    level DFixed.toNat (10^15) 19=1801 ∧
    level DFixed.toNat (10^15) 23=1637 ∧
    level DFixed.toNat (10^15) 29=1458 ∧
    globalLevel DFixed.toNat (10^15)=3511 := by
  rw [fixed_endpoints.2.1]
  change level 61659500186148162464100 (10^15) 5=3511 ∧
    level 61659500186148162464100 (10^15) 7=2967 ∧
    level 61659500186148162464100 (10^15) 11=2367 ∧
    level 61659500186148162464100 (10^15) 13=2177 ∧
    level 61659500186148162464100 (10^15) 17=1904 ∧
    level 61659500186148162464100 (10^15) 19=1801 ∧
    level 61659500186148162464100 (10^15) 23=1637 ∧
    level 61659500186148162464100 (10^15) 29=1458 ∧
    globalLevel 61659500186148162464100 (10^15)=3511
  have h5 : Nat.sqrt (61659500186148162464100/(5*10^15))=3511 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h7 : Nat.sqrt (61659500186148162464100/(7*10^15))=2967 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h11 : Nat.sqrt (61659500186148162464100/(11*10^15))=2367 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h13 : Nat.sqrt (61659500186148162464100/(13*10^15))=2177 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h17 : Nat.sqrt (61659500186148162464100/(17*10^15))=1904 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h19 : Nat.sqrt (61659500186148162464100/(19*10^15))=1801 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h23 : Nat.sqrt (61659500186148162464100/(23*10^15))=1637 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h29 : Nat.sqrt (61659500186148162464100/(29*10^15))=1458 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  simp only [level,globalLevel,h5,h7,h11,h13,h17,h19,h23,h29]
  decide +kernel

theorem source_levels_bounded {q : ℕ} (hq : 5≤q) :
    1≤level DFixed.toNat (10^15) q ∧ level DFixed.toNat (10^15) q≤3511 := by
  refine ⟨level_ge_one _ _ _,?_⟩
  have h := level_le_global DFixed.toNat (by norm_num : 0<(10^15 : ℕ)) hq
  rwa [source_levels.2.2.2.2.2.2.2.2] at h

theorem W_values : Wq 5=3511 ∧ Wq 7=2967 ∧ Wq 11=2367 ∧ Wq 13=2177 ∧ Wq 17=1904 ∧ Wq 19=1801 ∧ Wq 23=1637 ∧ Wq 29=1458 := by
  simp only [Wq,source_levels.1,source_levels.2.1,source_levels.2.2.1,source_levels.2.2.2.1,source_levels.2.2.2.2.1,source_levels.2.2.2.2.2.1,source_levels.2.2.2.2.2.2.1,source_levels.2.2.2.2.2.2.2.1]
  norm_num

theorem prefix_values : buchstabPrefix ∅ primes.toFinset 5=∅ ∧
    buchstabPrefix ∅ primes.toFinset 7={5} ∧
    buchstabPrefix ∅ primes.toFinset 11={5,7} ∧
    buchstabPrefix ∅ primes.toFinset 13={5,7,11} ∧
    buchstabPrefix ∅ primes.toFinset 17={5,7,11,13} ∧
    buchstabPrefix ∅ primes.toFinset 19={5,7,11,13,17} ∧
    buchstabPrefix ∅ primes.toFinset 23={5,7,11,13,17,19} ∧
    buchstabPrefix ∅ primes.toFinset 29={5,7,11,13,17,19,23} := by
  norm_num [buchstabPrefix,primes,Finset.filter_insert,Finset.filter_singleton]

theorem density_exact : sieveDensity primes.toFinset=(32805/164749 : ℝ) := by
  norm_num [sieveDensity,primes]

theorem prefix17_truncated : Wq 17<(primeProduct (buchstabPrefix ∅ primes.toFinset 17) : ℝ) := by
  rw [W_values.2.2.2.2.1,prefix_values.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix17_normalized : normalizedJ ({5,7,11,13} : Finset ℕ) 1904=(4989/5005 : ℝ) := by
  have hs : ({5,7,11,13} : Finset ℕ).powerset=
      {∅,{5},{7},{11},{13},{5,7},{5,11},{5,13},{7,11},{7,13},{11,13},{5,7,11},{5,7,13},{5,11,13},{7,11,13},{5,7,11,13}} := by decide +kernel
  rw [normalizedJ,supportSum,hs]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [sieveDensity,jWeight]

theorem prefix19_truncated : Wq 19<(primeProduct (buchstabPrefix ∅ primes.toFinset 19) : ℝ) := by
  rw [W_values.2.2.2.2.2.1,prefix_values.2.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix19_normalized : normalizedJ ({5,7,11,13,17} : Finset ℕ) 1801=(2407/2431 : ℝ) := by
  have hs : ({5,7,11,13,17} : Finset ℕ).powerset=
      {∅,{5},{7},{11},{13},{17},{5,7},{5,11},{5,13},{5,17},{7,11},{7,13},{7,17},{11,13},{11,17},{13,17},{5,7,11},{5,7,13},{5,7,17},{5,11,13},{5,11,17},{5,13,17},{7,11,13},{7,11,17},{7,13,17},{11,13,17},{5,7,11,13},{5,7,11,17},{5,7,13,17},{5,11,13,17},{7,11,13,17},{5,7,11,13,17}} := by decide +kernel
  rw [normalizedJ,supportSum,hs]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [sieveDensity,jWeight]

theorem prefix23_truncated : Wq 23<(primeProduct (buchstabPrefix ∅ primes.toFinset 23) : ℝ) := by
  rw [W_values.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix23_normalized : normalizedJ ({5,7,11,13,17,19} : Finset ℕ) 1637=(315995/323323 : ℝ) := by
  have hs : ({5,7,11,13,17,19} : Finset ℕ).powerset=
      {∅,{5},{7},{11},{13},{17},{19},{5,7},{5,11},{5,13},{5,17},{5,19},{7,11},{7,13},{7,17},{7,19},{11,13},{11,17},{11,19},{13,17},{13,19},{17,19},{5,7,11},{5,7,13},{5,7,17},{5,7,19},{5,11,13},{5,11,17},{5,11,19},{5,13,17},{5,13,19},{5,17,19},{7,11,13},{7,11,17},{7,11,19},{7,13,17},{7,13,19},{7,17,19},{11,13,17},{11,13,19},{11,17,19},{13,17,19},{5,7,11,13},{5,7,11,17},{5,7,11,19},{5,7,13,17},{5,7,13,19},{5,7,17,19},{5,11,13,17},{5,11,13,19},{5,11,17,19},{5,13,17,19},{7,11,13,17},{7,11,13,19},{7,11,17,19},{7,13,17,19},{11,13,17,19},{5,7,11,13,17},{5,7,11,13,19},{5,7,11,17,19},{5,7,13,17,19},{5,11,13,17,19},{7,11,13,17,19},{5,7,11,13,17,19}} := by decide +kernel
  rw [normalizedJ,supportSum,hs]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [sieveDensity,jWeight]

theorem prefix29_truncated : Wq 29<(primeProduct (buchstabPrefix ∅ primes.toFinset 29) : ℝ) := by
  rw [W_values.2.2.2.2.2.2.2,prefix_values.2.2.2.2.2.2.2]
  norm_num [primeProduct]

theorem prefix29_normalized : normalizedJ ({5,7,11,13,17,19,23} : Finset ℕ) 1458=(35311473/37182145 : ℝ) := by
  have hs : ({5,7,11,13,17,19,23} : Finset ℕ).powerset=
      {∅,{5},{7},{11},{13},{17},{19},{23},{5,7},{5,11},{5,13},{5,17},{5,19},{5,23},{7,11},{7,13},{7,17},{7,19},{7,23},{11,13},{11,17},{11,19},{11,23},{13,17},{13,19},{13,23},{17,19},{17,23},{19,23},{5,7,11},{5,7,13},{5,7,17},{5,7,19},{5,7,23},{5,11,13},{5,11,17},{5,11,19},{5,11,23},{5,13,17},{5,13,19},{5,13,23},{5,17,19},{5,17,23},{5,19,23},{7,11,13},{7,11,17},{7,11,19},{7,11,23},{7,13,17},{7,13,19},{7,13,23},{7,17,19},{7,17,23},{7,19,23},{11,13,17},{11,13,19},{11,13,23},{11,17,19},{11,17,23},{11,19,23},{13,17,19},{13,17,23},{13,19,23},{17,19,23},{5,7,11,13},{5,7,11,17},{5,7,11,19},{5,7,11,23},{5,7,13,17},{5,7,13,19},{5,7,13,23},{5,7,17,19},{5,7,17,23},{5,7,19,23},{5,11,13,17},{5,11,13,19},{5,11,13,23},{5,11,17,19},{5,11,17,23},{5,11,19,23},{5,13,17,19},{5,13,17,23},{5,13,19,23},{5,17,19,23},{7,11,13,17},{7,11,13,19},{7,11,13,23},{7,11,17,19},{7,11,17,23},{7,11,19,23},{7,13,17,19},{7,13,17,23},{7,13,19,23},{7,17,19,23},{11,13,17,19},{11,13,17,23},{11,13,19,23},{11,17,19,23},{13,17,19,23},{5,7,11,13,17},{5,7,11,13,19},{5,7,11,13,23},{5,7,11,17,19},{5,7,11,17,23},{5,7,11,19,23},{5,7,13,17,19},{5,7,13,17,23},{5,7,13,19,23},{5,7,17,19,23},{5,11,13,17,19},{5,11,13,17,23},{5,11,13,19,23},{5,11,17,19,23},{5,13,17,19,23},{7,11,13,17,19},{7,11,13,17,23},{7,11,13,19,23},{7,11,17,19,23},{7,13,17,19,23},{11,13,17,19,23},{5,7,11,13,17,19},{5,7,11,13,17,23},{5,7,11,13,19,23},{5,7,11,17,19,23},{5,7,13,17,19,23},{5,11,13,17,19,23},{7,11,13,17,19,23},{5,7,11,13,17,19,23}} := by decide +kernel
  rw [normalizedJ,supportSum,hs]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [sieveDensity,jWeight]

theorem prefix_normalized_values :
    normalizedJ (buchstabPrefix ∅ primes.toFinset 5) (Wq 5)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 7) (Wq 7)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 11) (Wq 11)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 13) (Wq 13)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 17) (Wq 17)=(4989/5005 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 19) (Wq 19)=(2407/2431 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 23) (Wq 23)=(315995/323323 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 29) (Wq 29)=(35311473/37182145 : ℝ) := by
  rw [prefix_values.1,prefix_values.2.1,prefix_values.2.2.1,prefix_values.2.2.2.1,prefix_values.2.2.2.2.1,prefix_values.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.1,prefix_values.2.2.2.2.2.2.2,
    W_values.1,W_values.2.1,W_values.2.2.1,W_values.2.2.2.1,W_values.2.2.2.2.1,W_values.2.2.2.2.2.1,W_values.2.2.2.2.2.2.1,W_values.2.2.2.2.2.2.2]
  refine ⟨?_,?_,?_,?_, prefix17_normalized,prefix19_normalized,prefix23_normalized,prefix29_normalized⟩
  · exact normalized_full_product (by simp) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])

theorem baseline_loss_exact : buchstabBaselineLoss ∅ primes.toFinset Wq=(24461143022774884112/2969124185784504856437 : ℝ) := by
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
  have h29 := prefix_normalized_values.2.2.2.2.2.2.2
  rw [prefix_values.2.2.2.2.2.2.2] at h29
  simp only [buchstabBaselineLoss,Finset.empty_union]
  simp only [primes,List.toFinset_cons,List.toFinset_nil] at h5 h7 h11 h13 h17 h19 h23 h29 ⊢
  norm_num [h5,h7,h11,h13,h17,h19,h23,h29,buchstabPrefix,Finset.filter_insert,Finset.filter_singleton,sieveDensity]

theorem baseline_loss_positive : 0<buchstabBaselineLoss ∅ primes.toFinset Wq := by
  rw [baseline_loss_exact]
  norm_num

theorem main_loss_normalized_upper (M : ℕ) :
    buchstabMainLoss M ∅ primes.toFinset Wq≤goldbachDensity M primes.toFinset*(24461143022774884112/2969124185784504856437 : ℝ) := by
  have h := buchstabMainLoss_le_baseline M (P:=∅) (Q:=primes.toFinset)
    (by simpa using primes_valid) Wq (fun q _ => by
      change (1 : ℝ)≤(level DFixed.toNat (10^15) q : ℝ)
      exact_mod_cast level_ge_one DFixed.toNat (10^15) q)
  simpa only [Finset.empty_union,baseline_loss_exact] using h

end Rung7
end SourcePower
end Goldbach

import Goldbach.Rung4SourceEndpoints
import Goldbach.Rung3JointCount

/-! Actual fifth-stage levels and three truncated source prefixes. -/
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung4
open ArithmeticSupports SelbergCounting LogGridDP LogDP

def Wq (q : ℕ) : ℝ := (level DFixed.toNat (10^15) q : ℝ)

theorem source_levels : level DFixed.toNat (10^15) 5=589 ∧
    level DFixed.toNat (10^15) 7=498 ∧
    level DFixed.toNat (10^15) 11=397 ∧
    level DFixed.toNat (10^15) 13=365 ∧
    level DFixed.toNat (10^15) 17=319 ∧
    level DFixed.toNat (10^15) 19=302 ∧
    globalLevel DFixed.toNat (10^15)=589 := by
  rw [fixed_endpoints.2.1]
  change level 1737800828749373610553 (10^15) 5=589 ∧
    level 1737800828749373610553 (10^15) 7=498 ∧
    level 1737800828749373610553 (10^15) 11=397 ∧
    level 1737800828749373610553 (10^15) 13=365 ∧
    level 1737800828749373610553 (10^15) 17=319 ∧
    level 1737800828749373610553 (10^15) 19=302 ∧
    globalLevel 1737800828749373610553 (10^15)=589
  have h5 : Nat.sqrt (1737800828749373610553/(5*10^15))=589 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h7 : Nat.sqrt (1737800828749373610553/(7*10^15))=498 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h11 : Nat.sqrt (1737800828749373610553/(11*10^15))=397 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h13 : Nat.sqrt (1737800828749373610553/(13*10^15))=365 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h17 : Nat.sqrt (1737800828749373610553/(17*10^15))=319 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h19 : Nat.sqrt (1737800828749373610553/(19*10^15))=302 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  simp only [level,globalLevel,h5,h7,h11,h13,h17,h19]
  decide +kernel

theorem source_levels_bounded {q : ℕ} (hq : 5≤q) :
    1≤level DFixed.toNat (10^15) q ∧ level DFixed.toNat (10^15) q≤589 := by
  refine ⟨level_ge_one _ _ _,?_⟩
  have h := level_le_global DFixed.toNat (by norm_num : 0<(10^15 : ℕ)) hq
  rwa [source_levels.2.2.2.2.2.2] at h

theorem W_values : Wq 5=589 ∧ Wq 7=498 ∧ Wq 11=397 ∧ Wq 13=365 ∧ Wq 17=319 ∧ Wq 19=302 := by
  simp only [Wq,source_levels.1,source_levels.2.1,source_levels.2.2.1,source_levels.2.2.2.1,source_levels.2.2.2.2.1,source_levels.2.2.2.2.2.1]
  norm_num

theorem prefix_values : buchstabPrefix ∅ primes.toFinset 5=∅ ∧
    buchstabPrefix ∅ primes.toFinset 7={5} ∧
    buchstabPrefix ∅ primes.toFinset 11={5,7} ∧
    buchstabPrefix ∅ primes.toFinset 13={5,7,11} ∧
    buchstabPrefix ∅ primes.toFinset 17={5,7,11,13} ∧
    buchstabPrefix ∅ primes.toFinset 19={5,7,11,13,17} := by
  norm_num [buchstabPrefix,primes,Finset.filter_insert,Finset.filter_singleton]

theorem density_exact : sieveDensity primes.toFinset=(405/1729 : ℝ) := by
  norm_num [sieveDensity,primes]

theorem prefix13_truncated : Wq 13<(primeProduct (buchstabPrefix ∅ primes.toFinset 13) : ℝ) := by
  rw [W_values.2.2.2.1,prefix_values.2.2.2.1]
  norm_num [primeProduct]

theorem prefix13_normalized : normalizedJ ({5,7,11} : Finset ℕ) 365=(377/385 : ℝ) := by
  have hs : ({5,7,11} : Finset ℕ).powerset=
      {∅,{5},{7},{11},{5,7},{5,11},{7,11},{5,7,11}} := by decide +kernel
  rw [normalizedJ,supportSum,hs]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [sieveDensity,jWeight]

theorem prefix17_truncated : Wq 17<(primeProduct (buchstabPrefix ∅ primes.toFinset 17) : ℝ) := by
  rw [W_values.2.2.2.2.1,prefix_values.2.2.2.2.1]
  norm_num [primeProduct]

theorem prefix17_normalized : normalizedJ ({5,7,11,13} : Finset ℕ) 319=(953/1001 : ℝ) := by
  have hs : ({5,7,11,13} : Finset ℕ).powerset=
      {∅,{5},{7},{11},{13},{5,7},{5,11},{5,13},{7,11},{7,13},{11,13},{5,7,11},{5,7,13},{5,11,13},{7,11,13},{5,7,11,13}} := by decide +kernel
  rw [normalizedJ,supportSum,hs]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [sieveDensity,jWeight]

theorem prefix19_truncated : Wq 19<(primeProduct (buchstabPrefix ∅ primes.toFinset 19) : ℝ) := by
  rw [W_values.2.2.2.2.2,prefix_values.2.2.2.2.2]
  norm_num [primeProduct]

theorem prefix19_normalized : normalizedJ ({5,7,11,13,17} : Finset ℕ) 302=(11259/12155 : ℝ) := by
  have hs : ({5,7,11,13,17} : Finset ℕ).powerset=
      {∅,{5},{7},{11},{13},{17},{5,7},{5,11},{5,13},{5,17},{7,11},{7,13},{7,17},{11,13},{11,17},{13,17},{5,7,11},{5,7,13},{5,7,17},{5,11,13},{5,11,17},{5,13,17},{7,11,13},{7,11,17},{7,13,17},{11,13,17},{5,7,11,13},{5,7,11,17},{5,7,13,17},{5,11,13,17},{7,11,13,17},{5,7,11,13,17}} := by decide +kernel
  rw [normalizedJ,supportSum,hs]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [sieveDensity,jWeight]

theorem prefix_normalized_values :
    normalizedJ (buchstabPrefix ∅ primes.toFinset 5) (Wq 5)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 7) (Wq 7)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 11) (Wq 11)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 13) (Wq 13)=(377/385 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 17) (Wq 17)=(953/1001 : ℝ) ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 19) (Wq 19)=(11259/12155 : ℝ) := by
  rw [prefix_values.1,prefix_values.2.1,prefix_values.2.2.1,prefix_values.2.2.2.1,prefix_values.2.2.2.2.1,prefix_values.2.2.2.2.2,
    W_values.1,W_values.2.1,W_values.2.2.1,W_values.2.2.2.1,W_values.2.2.2.2.1,W_values.2.2.2.2.2]
  refine ⟨?_,?_,?_, prefix13_normalized,prefix17_normalized,prefix19_normalized⟩
  · exact normalized_full_product (by simp) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])

theorem baseline_loss_exact : buchstabBaselineLoss ∅ primes.toFinset Wq=(82282823056/3782210368365 : ℝ) := by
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
  have h19 := prefix_normalized_values.2.2.2.2.2
  rw [prefix_values.2.2.2.2.2] at h19
  simp only [buchstabBaselineLoss,Finset.empty_union]
  simp only [primes,List.toFinset_cons,List.toFinset_nil] at h5 h7 h11 h13 h17 h19 ⊢
  norm_num [h5,h7,h11,h13,h17,h19,buchstabPrefix,Finset.filter_insert,Finset.filter_singleton,sieveDensity]

theorem baseline_loss_positive : 0<buchstabBaselineLoss ∅ primes.toFinset Wq := by
  rw [baseline_loss_exact]
  norm_num

theorem main_loss_normalized_upper (M : ℕ) :
    buchstabMainLoss M ∅ primes.toFinset Wq≤goldbachDensity M primes.toFinset*(82282823056/3782210368365 : ℝ) := by
  have h := buchstabMainLoss_le_baseline M (P:=∅) (Q:=primes.toFinset)
    (by simpa using primes_valid) Wq (fun q _ => by
      change (1 : ℝ)≤(level DFixed.toNat (10^15) q : ℝ)
      exact_mod_cast level_ge_one DFixed.toNat (10^15) q)
  simpa only [Finset.empty_union,baseline_loss_exact] using h

end Rung4
end SourcePower
end Goldbach

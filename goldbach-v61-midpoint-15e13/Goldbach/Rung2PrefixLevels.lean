import Goldbach.Rung2SourceEndpoints
import Goldbach.Rung1JointCount

/-! Exact levels and finite denominators for the first stage with a truncated
core prefix: the q=13 prefix omits its full product 385 at level 148. -/
set_option Elab.async false
set_option maxRecDepth 10000
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung2
open ArithmeticSupports SelbergCounting LogGridDP LogDP

def Wq (q : ℕ) : ℝ := (level DFixed.toNat (10^15) q : ℝ)

theorem source_levels : level DFixed.toNat (10^15) 5=240 ∧
    level DFixed.toNat (10^15) 7=202 ∧ level DFixed.toNat (10^15) 11=161 ∧
    level DFixed.toNat (10^15) 13=148 ∧ globalLevel DFixed.toNat (10^15)=240 := by
  rw [fixed_endpoints.2.1]
  change level 288403150312660180455 (10^15) 5=240 ∧
    level 288403150312660180455 (10^15) 7=202 ∧ level 288403150312660180455 (10^15) 11=161 ∧
    level 288403150312660180455 (10^15) 13=148 ∧ globalLevel 288403150312660180455 (10^15)=240
  have h5 : Nat.sqrt (288403150312660180455/(5*10^15))=240 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h7 : Nat.sqrt (288403150312660180455/(7*10^15))=202 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h11 : Nat.sqrt (288403150312660180455/(11*10^15))=161 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  have h13 : Nat.sqrt (288403150312660180455/(13*10^15))=148 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; norm_num
    · apply Nat.le_sqrt.mpr; norm_num
  simp only [level,globalLevel,h5,h7,h11,h13]
  decide +kernel

theorem source_levels_bounded {q : ℕ} (hq : 5≤q) :
    1≤level DFixed.toNat (10^15) q ∧ level DFixed.toNat (10^15) q≤240 := by
  refine ⟨level_ge_one _ _ _,?_⟩
  have h := level_le_global DFixed.toNat (by norm_num : 0<(10^15 : ℕ)) hq
  rwa [source_levels.2.2.2.2] at h

theorem W_values : Wq 5=240 ∧ Wq 7=202 ∧ Wq 11=161 ∧ Wq 13=148 := by
  simp only [Wq,source_levels.1,source_levels.2.1,source_levels.2.2.1,source_levels.2.2.2.1]
  norm_num

theorem prefix_values : buchstabPrefix ∅ primes.toFinset 5=∅ ∧
    buchstabPrefix ∅ primes.toFinset 7={5} ∧
    buchstabPrefix ∅ primes.toFinset 11={5,7} ∧
    buchstabPrefix ∅ primes.toFinset 13={5,7,11} := by
  norm_num [buchstabPrefix,primes,Finset.filter_insert,Finset.filter_singleton]

theorem density_exact : sieveDensity primes.toFinset=(27/91 : ℝ) := by
  norm_num [sieveDensity,primes]

theorem last_prefix_truncated : Wq 13<(primeProduct (buchstabPrefix ∅ primes.toFinset 13) : ℝ) := by
  rw [W_values.2.2.2,prefix_values.2.2.2]
  norm_num [primeProduct]

theorem last_prefix_normalized : normalizedJ ({5,7,11} : Finset ℕ) 148=(377/385 : ℝ) := by
  have hs : ({5,7,11} : Finset ℕ).powerset=
      {∅,{5},{7},{11},{5,7},{5,11},{7,11},{5,7,11}} := by decide +kernel
  rw [normalizedJ,supportSum,hs]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [sieveDensity,jWeight]

theorem prefix_normalized_values :
    normalizedJ (buchstabPrefix ∅ primes.toFinset 5) (Wq 5)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 7) (Wq 7)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 11) (Wq 11)=1 ∧
    normalizedJ (buchstabPrefix ∅ primes.toFinset 13) (Wq 13)=(377/385 : ℝ) := by
  rw [prefix_values.1,prefix_values.2.1,prefix_values.2.2.1,prefix_values.2.2.2,
    W_values.1,W_values.2.1,W_values.2.2.1,W_values.2.2.2]
  refine ⟨?_,?_,?_,last_prefix_normalized⟩
  · exact normalized_full_product (by simp) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])
  · exact normalized_full_product (by norm_num) (by norm_num [primeProduct])

theorem baseline_loss_exact : buchstabBaselineLoss ∅ primes.toFinset Wq=(16/4147 : ℝ) := by
  have h5 := prefix_normalized_values.1
  have h7 := prefix_normalized_values.2.1
  have h11 := prefix_normalized_values.2.2.1
  have h13 := prefix_normalized_values.2.2.2
  rw [prefix_values.1] at h5
  rw [prefix_values.2.1] at h7
  rw [prefix_values.2.2.1] at h11
  rw [prefix_values.2.2.2] at h13
  simp only [buchstabBaselineLoss,Finset.empty_union]
  simp only [primes,List.toFinset_cons,List.toFinset_nil] at h5 h7 h11 h13 ⊢
  norm_num [h5,h7,h11,h13,buchstabPrefix,Finset.filter_insert,Finset.filter_singleton,sieveDensity]

theorem main_loss_normalized_upper (M : ℕ) :
    buchstabMainLoss M ∅ primes.toFinset Wq≤goldbachDensity M primes.toFinset*(16/4147 : ℝ) := by
  have h := buchstabMainLoss_le_baseline M (P:=∅) (Q:=primes.toFinset)
    (by simpa using primes_valid) Wq (fun q _ => by
      change (1 : ℝ)≤(level DFixed.toNat (10^15) q : ℝ)
      exact_mod_cast level_ge_one DFixed.toNat (10^15) q)
  simpa only [Finset.empty_union,baseline_loss_exact] using h

end Rung2
end SourcePower
end Goldbach

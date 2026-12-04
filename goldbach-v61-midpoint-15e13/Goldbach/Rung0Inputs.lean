import Goldbach.GridLevelFamily

/-! Exact input data for the first revision-4 DP loop. The D value is a
recorded fixed-point endpoint; its identity with the source's pow_iv output
is not asserted here. All subsequent integer/logarithm statements are checked. -/
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace Goldbach
namespace LogGridDP
namespace Rung0
open FixedPoint Logarithm

def scale : ℤ := 1000000000000000
def capacity : ℕ := 885
def Dnum : ℕ := 190546071796324677946
def primes : List ℕ := [5,7]


run_cmd do
  let out ← IO.getStdout
  out.putStrLn "Checking support"
  out.flush

theorem primes_nodup : primes.Nodup := by decide +kernel

run_cmd do
  let out ← IO.getStdout
  out.putStrLn "Checking primality"
  out.flush

theorem primes_valid : ∀ p ∈ primes, p.Prime ∧ 5 ≤ p := by
  norm_num [primes]

run_cmd do
  let out ← IO.getStdout
  out.putStrLn "Checking log196_interval"
  out.flush

theorem log196_interval : lnInteger 196 = ⟨5278114659230517,5278114659230518⟩ := by
  rw [← integerKernel_eq (by decide : 5 ≤ (196 : ℕ)) (by decide : (196 : ℕ) ≤ 20000)]
  decide +kernel

run_cmd do
  let out ← IO.getStdout
  out.putStrLn "Checking log35_interval"
  out.flush

theorem log35_interval : lnInteger 35 = ⟨3555348061489413,3555348061489414⟩ := by
  rw [← integerKernel_eq (by decide : 5 ≤ (35 : ℕ)) (by decide : (35 : ℕ) ≤ 20000)]
  decide +kernel

run_cmd do
  let out ← IO.getStdout
  out.putStrLn "Checking log36_interval"
  out.flush

theorem log36_interval : lnInteger 36 = ⟨3583518938456110,3583518938456111⟩ := by
  rw [← integerKernel_eq (by decide : 5 ≤ (36 : ℕ)) (by decide : (36 : ℕ) ≤ 20000)]
  decide +kernel

run_cmd do
  let out ← IO.getStdout
  out.putStrLn "Checking capacity_eq"
  out.flush

theorem capacity_eq : budget paperGrid (lnInteger 196) = capacity := by
  rw [log196_interval]
  decide +kernel

run_cmd do
  let out ← IO.getStdout
  out.putStrLn "Checking first_levels"
  out.flush

theorem first_levels : level Dnum (10^15) 5 = 195 ∧ level Dnum (10^15) 7 = 164 ∧
    globalLevel Dnum (10^15) = 195 := by
  have h5 : Nat.sqrt (Dnum/(5*10^15)) = 195 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      apply Nat.sqrt_lt.mpr
      norm_num [Dnum]
    · apply Nat.le_sqrt.mpr
      norm_num [Dnum]
  have h7 : Nat.sqrt (Dnum/(7*10^15)) = 164 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      apply Nat.sqrt_lt.mpr
      norm_num [Dnum]
    · apply Nat.le_sqrt.mpr
      norm_num [Dnum]
  simp only [level,globalLevel,h5,h7]
  decide +kernel

run_cmd do
  let out ← IO.getStdout
  out.putStrLn "Checking levels_bounded"
  out.flush

theorem levels_bounded {q : ℕ} (hq : 5 ≤ q) : 1 ≤ level Dnum (10^15) q ∧ level Dnum (10^15) q ≤ 196 := by
  refine ⟨level_ge_one _ _ _,?_⟩
  have h := level_le_global Dnum (by norm_num : 0 < (10^15 : ℕ)) hq
  rw [first_levels.2.2] at h
  omega

run_cmd do
  let out ← IO.getStdout
  out.putStrLn "Checking extraction_indices"
  out.flush

theorem extraction_indices :
    sourceLowerCut capacity 35 = 592 ∧ sourceUpperCut capacity 35 = 593 ∧
    sourceLowerCut capacity 36 = 597 ∧ sourceUpperCut capacity 36 = 598 := by
  simp only [sourceLowerCut,sourceUpperCut,show 5 ≤ (35 : ℕ) by decide,
    show 5 ≤ (36 : ℕ) by decide,if_true,log35_interval,log36_interval]
  decide +kernel

end Rung0
end LogGridDP
end Goldbach

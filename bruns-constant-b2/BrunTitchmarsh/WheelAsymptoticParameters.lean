import BrunTitchmarsh.Wheel
import Mathlib.Data.Int.GCD
import BrunTitchmarsh.RealDiscrepancy
import BrunTitchmarsh.JWheelConstant
import BrunTitchmarsh.Wheel210
import BrunTitchmarsh.Wheel30030
import BrunTitchmarsh.WheelSieve
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import BrunTitchmarsh.OptimalWeights
import BrunTitchmarsh.SelbergEta
import Mathlib.Data.Nat.Squarefree
import BrunTitchmarsh.PrimeCounting
import BrunTitchmarsh.PrimeSieve
import BrunTitchmarsh.RealLevelSieve
import BrunTitchmarsh.Asymptotic210Parameters

/-! Generic wheel parameters in the normalization already used for wheel 210.
These definitions and parameter identities do not assert a new counting asymptotic. -/
namespace BrunTitchmarsh
open Finset

theorem primeFactors_mul_prime_insert {M p : ℕ} (hM : 0 < M) (hp : p.Prime) :
    (M*p).primeFactors = insert p M.primeFactors := by
  rw [Nat.primeFactors_mul hM.ne' hp.ne_zero, hp.primeFactors]
  ext q
  simp only [mem_union, mem_singleton, mem_insert]
  tauto

theorem selbergEta_mul_new_prime {M p : ℕ} (hM : 0 < M) (hp : p.Prime) (hnew : ¬p ∣ M) :
    selbergEta (M*p) = selbergEta M + Real.log p / p := by
  have hn : p ∉ M.primeFactors := fun h => hnew (Nat.dvd_of_mem_primeFactors h)
  rw [selbergEta, primeFactors_mul_prime_insert hM hp, sum_insert hn, selbergEta]
  ring

end BrunTitchmarsh

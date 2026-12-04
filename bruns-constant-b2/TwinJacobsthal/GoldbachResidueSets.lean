import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Count
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.List.Prime
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Cast.Order.Ring

namespace TwinJacobsthal

def GoldbachSieveSupport (S : Finset ℕ) : Prop := ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p

theorem GoldbachSieveSupport.mono {S T : Finset ℕ} (hS : GoldbachSieveSupport S)
    (hTS : T ⊆ S) : GoldbachSieveSupport T := fun p hp => hS p (hTS hp)

theorem GoldbachSieveSupport.positive {S : Finset ℕ} (hS : GoldbachSieveSupport S) :
    ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos

theorem prime_coprime_six_of_ge_five {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    Nat.Coprime p 6 := by
  change Nat.Coprime p (2*3)
  exact Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes hp Nat.prime_two).mpr (by omega),
     (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)⟩

end TwinJacobsthal

import Subcubic.SelbergDenominator
import Mathlib.Tactic.NormNum.Prime

/-! Explicit factor lists certify scaled terms without reducing a
well-founded factorization algorithm inside one giant computation. -/
namespace Subcubic
open scoped BigOperators

theorem selbergScaledTerm_of_factors (scale n : ℕ) (l : List ℕ)
    (hn : n ≠ 0) (hprod : l.prod=n) (hprime : ∀ p ∈ l, p.Prime) :
    selbergScaledTerm scale n =
      if Odd n ∧ l.Nodup then scale/(∏ p ∈ l.toFinset, (p-1)) else 0 := by
  have hperm := Nat.primeFactorsList_unique hprod hprime
  have hset : l.toFinset=n.primeFactors := by
    ext p
    simpa only [Nat.primeFactors, List.mem_toFinset] using (hperm.mem_iff (a := p))
  have hsf : Squarefree n ↔ l.Nodup :=
    (Nat.squarefree_iff_nodup_primeFactorsList hn).trans hperm.nodup_iff.symm
  simp only [selbergScaledTerm, hsf, squarefreeTotient, ← hset]

theorem selbergScaledTerm_of_not_odd (scale n : ℕ) (h : ¬ Odd n) :
    selbergScaledTerm scale n = 0 := by
  simp only [selbergScaledTerm, h, false_and, if_false]

theorem selbergScaledBlock_step {scale start len v w : ℕ}
    (hb : selbergScaledBlock scale start len = v)
    (ht : selbergScaledTerm scale (start+len+1) = w) :
    selbergScaledBlock scale start (len+1) = v+w := by
  rw [selbergScaledBlock, hb, ht]

end Subcubic

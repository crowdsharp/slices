import TwinBrunSieve.FiveRoughSummatory
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

namespace TwinBrunSieve.Certificate52
open scoped BigOperators

theorem fiveRoughSieve_of_factor_list {n : ℕ} {l : List ℕ} (hn : n ≠ 0)
    (hprod : l.prod = n) (hp : ∀ p ∈ l, p.Prime) :
    fiveRoughSieve n = if l.Nodup ∧ n.Coprime 6 then
      ∏ p ∈ l.toFinset, (2/((p : ℚ)-2)) else 0 := by
  have h := Nat.primeFactorsList_unique hprod hp
  simp only [fiveRoughSieve_apply,Nat.squarefree_iff_nodup_primeFactorsList hn,← h.nodup_iff,
    Nat.primeFactors,← List.toFinset_eq_of_perm _ _ h]

theorem fiveRoughSieve_of_not_coprime {n : ℕ} (hn : ¬ n.Coprime 6) :
    fiveRoughSieve n = 0 := by
  rw [fiveRoughSieve_apply,if_neg (by tauto)]

end TwinBrunSieve.Certificate52

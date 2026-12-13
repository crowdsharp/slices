import AgrawalCyclotomicDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace AgrawalCyclotomicDag.OddRange19To27AgrawalShard

open scoped BigOperators
private theorem reject {n r j : ℕ} (h : Specs.agrawalCongruence n r) (hj : j < r)
    (hm : ((Finset.range (n+1)).filter (fun k => k%r=j)).sum
      (fun k => if (n-k)%2=0 then Nat.fast_choose n k else n-(Nat.fast_choose n k % n)) % n ≠
      ((if n%r=j then 1 else 0) + (if j=0 then n-1 else 0)) % n) : False := by
  apply hm
  simpa only [Nat.choose_eq_fast_choose] using h j hj
theorem odd_19_to_27_agrawal_ok : Specs.OddRange19To27AgrawalShardSpec := by
  intro n r hlo hhi hodd hrlo hrhi hcop hdiv h
  rcases (show n = 19 ∨ n = 21 ∨ n = 23 ∨ n = 25 ∨ n = 27 by omega) with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · exfalso
    have candidates : r = 13 ∨ r = 16 ∨ r = 17 ∨ r = 19 := by
      interval_cases r <;> first | omega | (exact False.elim ((by decide : ¬ Nat.Coprime _ _) hcop)) |
        (exact False.elim (hdiv (by decide)))
    let j := if r = 13 then 1 else if r = 16 then 2 else if r = 17 then 1 else if r = 19 then 3 else 0
    rcases candidates with rfl | rfl | rfl | rfl <;>
      exact reject h (j := j) (by decide) (by decide)
  · norm_num
  · exfalso
    have candidates : r = 7 ∨ r = 9 ∨ r = 11 ∨ r = 14 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 21 ∨ r = 22 ∨ r = 23 := by
      interval_cases r <;> first | omega | (exact False.elim ((by decide : ¬ Nat.Coprime _ _) hcop)) |
        (exact False.elim (hdiv (by decide)))
    let j := if r = 7 then 1 else if r = 9 then 1 else if r = 11 then 4 else if r = 14 then 1 else if r = 17 then 3 else if r = 18 then 2 else if r = 19 then 1 else if r = 21 then 5 else if r = 22 then 5 else if r = 23 then 5 else 0
    rcases candidates with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact reject h (j := j) (by decide) (by decide)
  · exfalso
    have candidates : r = 5 ∨ r = 10 ∨ r = 11 ∨ r = 16 ∨ r = 17 ∨ r = 19 ∨ r = 20 ∨ r = 22 ∨ r = 23 ∨ r = 25 := by
      interval_cases r <;> first | omega | (exact False.elim ((by decide : ¬ Nat.Coprime _ _) hcop)) |
        (exact False.elim (hdiv (by decide)))
    let j := if r = 5 then 0 else if r = 10 then 1 else if r = 11 then 1 else if r = 16 then 2 else if r = 17 then 1 else if r = 19 then 2 else if r = 20 then 1 else if r = 22 then 2 else if r = 23 then 1 else if r = 25 then 3 else 0
    rcases candidates with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact reject h (j := j) (by decide) (by decide)

#print axioms odd_19_to_27_agrawal_ok
end AgrawalCyclotomicDag.OddRange19To27AgrawalShard

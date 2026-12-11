import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SharpBounds

/-- Airtight Mathlib-bound spec: there exists a modulus `M ≥ 1` and a residue `r` (odd) such that
    every `k ≡ r (mod M)` is a Sierpinski number (`∀ n ≥ 1, ¬ (k·2^n + 1).Prime`), giving
    density `c ≤ 1 / M`. -/
def B24FermatProthSierpinskiDensityBound (c : ℝ) : Prop :=
  ∃ M r : ℕ, 1 ≤ M ∧ Odd r ∧ 2 ∣ M ∧ c ≤ (1 : ℝ) / (M : ℝ) ∧
    ∀ k : ℕ, k % M = r % M → ∀ n : ℕ, 1 ≤ n → ¬ (k * 2 ^ n + 1).Prime

end SharpBounds

namespace SharpBounds
private theorem periodReduce (n t p : ℕ) (h : 2^t ≡ 1 [MOD p]) :
    2^n ≡ 2^(n%t) [MOD p] := by
  calc
    2^n = 2^(n%t) * (2^t)^(n/t) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
    _ ≡ 2^(n%t) * 1^(n/t) [MOD p] := (h.pow (n/t)).mul_left _
    _ = _ := by simp
private def primesS : Finset ℕ := {3,5,7,13,17,241}
private def pickS (i : ℕ) : ℕ := (#[3, 5, 3, 241, 3, 5, 3, 13, 3, 5, 3, 7, 3, 5, 3, 17, 3, 5, 3, 13, 3, 5, 3, 7] : Array ℕ)[i]?.getD 0
set_option maxRecDepth 4096 in
private theorem residuesS : ∀ i : Fin 24, let p := pickS i;
    p ∈ primesS ∧ (2^24 ≡ 1 [MOD p]) ∧ (10675607*2^i.val + 1 ≡ 0 [MOD p]) := by
  intro i
  fin_cases i <;> decide
private theorem coveringS (n : ℕ) : ∃ p ∈ primesS, p ∣ (10675607*2^n+1) := by
  let i : Fin 24 := ⟨n%24,Nat.mod_lt _ (by decide)⟩
  obtain ⟨mem,per,val⟩ := residuesS i
  have e := (periodReduce n 24 _ per).mul_left 10675607
  refine ⟨pickS i,mem,?_⟩
  exact Nat.modEq_zero_iff_dvd.mp ((e.add_right 1).trans val)
theorem target_bound : B24FermatProthSierpinskiDensityBound (1/11184810) := by
  refine ⟨11184810,10675607,by decide,by decide,by decide,le_rfl,?_⟩
  intro k hk n hn hp
  obtain ⟨p,mem,hd⟩ := coveringS n
  have limits : ∀ p ∈ primesS, 2 ≤ p ∧ p ≤ 241 ∧ p ∣ 11184810 := by
    intro p h
    simp only [primesS,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨low,high,div⟩ := limits p mem
  have congr : k ≡ 10675607 [MOD p] := (show k ≡ 10675607 [MOD 11184810] from hk).of_dvd div
  have divides : p ∣ k*2^n+1 := Nat.modEq_zero_iff_dvd.mp
    (((congr.mul_right (2^n)).add_right 1).trans hd.modEq_zero_nat)
  have rle : 10675607 ≤ k := by
    rw [show 10675607%11184810=10675607 by decide] at hk
    exact hk ▸ Nat.mod_le k 11184810
  have v : 1 ≤ (2:ℕ)^n := pow_pos (by decide : 0 < (2:ℕ)) n
  have le := Nat.mul_le_mul_left k v
  rcases hp.eq_one_or_self_of_dvd _ divides with h | h <;> omega
end SharpBounds

#print axioms SharpBounds.target_bound

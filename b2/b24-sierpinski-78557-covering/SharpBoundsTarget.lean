import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Selfridge's theorem (1962) — `78557 * 2^n + 1` is composite
    for every `n ≥ 1` (via the 7-prime covering `{3, 5, 7, 13, 19, 37, 73}`, `C = 78557`). -/
def B24Sierpinski78557CoveringBound (C : ℝ) : Prop :=
  ∃ k : ℕ, Odd k ∧ 0 < k ∧ (k : ℝ) ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ¬ (k * 2 ^ n + 1).Prime

end SharpBounds

namespace SharpBounds
private theorem periodReduce (n t p : ℕ) (h : 2^t ≡ 1 [MOD p]) :
    2^n ≡ 2^(n%t) [MOD p] := by
  calc
    2^n = 2^(n%t) * (2^t)^(n/t) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
    _ ≡ 2^(n%t) * 1^(n/t) [MOD p] := (h.pow (n/t)).mul_left _
    _ = _ := by simp
private def primesS : Finset ℕ := {3,5,7,13,19,37,73}
private def pickS (i : ℕ) : ℕ := (#[3, 5, 3, 73, 3, 5, 3, 7, 3, 5, 3, 13, 3, 5, 3, 19, 3, 5, 3, 7, 3, 5, 3, 13, 3, 5, 3, 37, 3, 5, 3, 7, 3, 5, 3, 13] : Array ℕ)[i]?.getD 0
set_option maxRecDepth 4096 in
private theorem residuesS : ∀ i : Fin 36, let p := pickS i;
    p ∈ primesS ∧ (2^36 ≡ 1 [MOD p]) ∧ (78557*2^i.val + 1 ≡ 0 [MOD p]) := by
  intro i
  fin_cases i <;> decide
private theorem coveringS (n : ℕ) : ∃ p ∈ primesS, p ∣ (78557*2^n+1) := by
  let i : Fin 36 := ⟨n%36,Nat.mod_lt _ (by decide)⟩
  obtain ⟨mem,per,val⟩ := residuesS i
  have e := (periodReduce n 36 _ per).mul_left 78557
  refine ⟨pickS i,mem,?_⟩
  exact Nat.modEq_zero_iff_dvd.mp ((e.add_right 1).trans val)
private theorem compositeS (n : ℕ) : ¬ Nat.Prime (78557*2^n+1) := by
  obtain ⟨p,hm,hd⟩ := coveringS n
  have limits : ∀ p ∈ primesS, 2 ≤ p ∧ p ≤ 73 := by
    intro p h
    simp only [primesS,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hl,hu⟩ := limits p hm
  have powpos : 0 < (2:ℕ)^n := pow_pos (by decide) _
  intro hp
  rcases hp.eq_one_or_self_of_dvd _ hd with he | he <;> omega
theorem target_bound : B24Sierpinski78557CoveringBound (78557) := by
  exact ⟨78557,by decide,by decide,le_rfl,fun n _ => compositeS n⟩
end SharpBounds

#print axioms SharpBounds.target_bound

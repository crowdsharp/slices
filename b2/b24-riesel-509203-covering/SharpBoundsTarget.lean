import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Riesel's theorem (1956) — `509203 * 2^n - 1` is composite
    for every `n ≥ 1` (via the 6-prime covering `{3, 5, 7, 13, 17, 241}`, `C = 509203`). -/
def B24Riesel509203CoveringBound (C : ℝ) : Prop :=
  ∃ k : ℕ, Odd k ∧ 0 < k ∧ (k : ℝ) ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ¬ (k * 2 ^ n - 1).Prime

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
    p ∈ primesS ∧ (2^24 ≡ 1 [MOD p]) ∧ (509203*2^i.val ≡ 1 [MOD p]) := by
  intro i
  fin_cases i <;> decide
private theorem coveringS (n : ℕ) : ∃ p ∈ primesS, p ∣ (509203*2^n-1) := by
  let i : Fin 24 := ⟨n%24,Nat.mod_lt _ (by decide)⟩
  obtain ⟨mem,per,val⟩ := residuesS i
  have e := (periodReduce n 24 _ per).mul_left 509203
  refine ⟨pickS i,mem,?_⟩
  exact (e.trans val).symm.dvd'
private theorem compositeS (n : ℕ) : ¬ Nat.Prime (509203*2^n-1) := by
  obtain ⟨p,hm,hd⟩ := coveringS n
  have limits : ∀ p ∈ primesS, 2 ≤ p ∧ p ≤ 241 := by
    intro p h
    simp only [primesS,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hl,hu⟩ := limits p hm
  have powpos : 0 < (2:ℕ)^n := pow_pos (by decide) _
  intro hp
  rcases hp.eq_one_or_self_of_dvd _ hd with he | he <;> omega
theorem target_bound : B24Riesel509203CoveringBound (509203) := by
  exact ⟨509203,by decide,by decide,le_rfl,fun n _ => compositeS n⟩
end SharpBounds

#print axioms SharpBounds.target_bound

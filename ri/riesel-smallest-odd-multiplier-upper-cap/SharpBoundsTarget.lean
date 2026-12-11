import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Smallest Certified Odd Riesel Number Upper Bound (k₀ ≤ 509,203) (`riesel-smallest-odd-multiplier-upper-cap`):
    Upper bound on the smallest odd Riesel number certified by finite covering congruences. -/
def target_prop (C : ℝ) : Prop :=
  ∃ k : ℕ, k % 2 = 1 ∧ 1 ≤ k ∧ (k : ℝ) ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ¬ Nat.Prime (k * (2 ^ n) - 1)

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
private theorem coveringPrimeLimits {p : ℕ} (h : p ∈ primesS) : 2 ≤ p ∧ p ≤ 241 := by
  simp only [primesS, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem rieselProperDivisor (n : ℕ) :
    ∃ p ∈ primesS, p ∣ (509203 * 2 ^ n - 1) ∧ p < 509203 * 2 ^ n - 1 := by
  obtain ⟨p, hp, hdvd⟩ := coveringS n
  have hpos := Nat.two_pow_pos n
  exact ⟨p, hp, hdvd, by have := (coveringPrimeLimits hp).2; omega⟩

theorem target_bound : target_prop (509203) := by
  refine ⟨509203, by decide, by decide, le_rfl, ?_⟩
  intro n _ hp
  obtain ⟨p, hmem, hdvd, hlt⟩ := rieselProperDivisor n
  have hlarge := (coveringPrimeLimits hmem).1
  rcases hp.eq_one_or_self_of_dvd _ hdvd with he | he <;> omega
end SharpBounds

#print axioms SharpBounds.target_bound

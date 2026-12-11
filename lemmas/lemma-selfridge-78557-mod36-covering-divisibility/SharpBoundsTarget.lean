import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Selfridge's 7-Prime Covering Certificate (∀ n ≥ 1, ∃ p ∈ {3, 5, 7, 13, 19, 37, 73}, p ∣ 78557 · 2^n + 1) (`lemma-selfridge-78557-mod36-covering-divisibility`): Proves unconditionally by periodicity of 2^n modulo 36 (since lcm(2, 4, 3, 12, 18, 36, 9) = 36 covers {3, 5, 7, 13, 19, 37, 73}) that 78,557 · 2^n + 1 is strictly composite for every positive integer n. -/
def lemma_selfridge_78557_mod36_covering_divisibility_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ p ∈ ({3, 5, 7, 13, 19, 37, 73} : Finset ℕ),
      p ∣ (78557 * (2 ^ n) + 1) ∧ p < 78557 * (2 ^ n) + 1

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
private theorem coveringPrimeLimits {p : ℕ} (h : p ∈ primesS) : 2 ≤ p ∧ p ≤ 73 := by
  simp only [primesS, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem selfridgeProperDivisor (n : ℕ) :
    ∃ p ∈ primesS, p ∣ (78557 * 2 ^ n + 1) ∧ p < 78557 * 2 ^ n + 1 := by
  obtain ⟨p, hp, hdvd⟩ := coveringS n
  have hpos := Nat.two_pow_pos n
  exact ⟨p, hp, hdvd, by have := (coveringPrimeLimits hp).2; omega⟩

theorem target_lemma : lemma_selfridge_78557_mod36_covering_divisibility_spec := by
  intro n _
  exact selfridgeProperDivisor n

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

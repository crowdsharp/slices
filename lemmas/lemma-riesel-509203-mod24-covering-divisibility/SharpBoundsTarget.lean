import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Riesel's 6-Prime Covering Certificate (∀ n ≥ 1, ∃ p ∈ {3, 5, 7, 13, 17, 241}, p ∣ 509203 · 2^n − 1) (`lemma-riesel-509203-mod24-covering-divisibility`): Proves by 24-periodic congruence check on n mod 24 that 509,203 · 2^n − 1 is divisible by at least one prime in {3, 5, 7, 13, 17, 241} (strictly smaller than 509,203 · 2^n − 1) for all n ≥ 1. -/
def lemma_riesel_509203_mod24_covering_divisibility_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ p ∈ ({3, 5, 7, 13, 17, 241} : Finset ℕ),
      p ∣ (509203 * (2 ^ n) - 1) ∧ p < 509203 * (2 ^ n) - 1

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

theorem target_lemma : lemma_riesel_509203_mod24_covering_divisibility_spec := by
  intro n _
  exact rieselProperDivisor n

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-prime-factor-mod4-eq3/ -/

import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Every natural number `n ≡ 3 (mod 4)` has at least one prime divisor `p ≡ 3 (mod 4)`. -/
def prime_factor_mod4_eq3_spec : Prop :=
  ∀ n : ℕ, n % 4 = 3 → ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ p % 4 = 3

theorem target_lemma : prime_factor_mod4_eq3_spec := by
  intro n
  induction n using Nat.recOnMul with
  | zero => norm_num
  | one => norm_num
  | prime p hp => exact fun h => ⟨p, hp, dvd_rfl, h⟩
  | mul a b ia ib =>
    intro h
    have hab : a % 4 = 3 ∨ b % 4 = 3 := by
      rw [Nat.mul_mod] at h
      have ha := Nat.mod_lt a (by decide : 0 < 4)
      have hb := Nat.mod_lt b (by decide : 0 < 4)
      interval_cases a % 4 <;> interval_cases b % 4 <;> simp_all
    rcases hab with ha | hb
    · obtain ⟨p, hp, hd, hm⟩ := ia ha
      exact ⟨p, hp, dvd_mul_of_dvd_left hd _, hm⟩
    · obtain ⟨p, hp, hd, hm⟩ := ib hb
      exact ⟨p, hp, dvd_mul_of_dvd_right hd _, hm⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

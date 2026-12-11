import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_four_exponentials_rank1_dependent_counterexample/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Necessity of ℚ-Linear Independence: When (x₁, x₂) = (1, 2) and (y₁, y₂) = (ln 2, ln 3), ALL FOUR Exponentials (2, 3, 4, 9) Are Algebraic Integers! (`lemma-four-exponentials-rank1-dependent-counterexample`): Demonstrates why BOTH pairs (x₁, x₂) and (y₁, y₂) must be ℚ-linearly independent in the Four Exponentials Conjecture: taking (1, 2) (dependent) and (ln 2, ln 3) (ℚ-independent by unique prime factorization 2^c ≠ 3^d!) makes all four exponentials 2, 3, 4, 9 rational integers! -/
def lemma_four_exponentials_rank1_dependent_counterexample_spec : Prop :=
  (∀ c d : ℤ, (2 : ℝ) ^ c = (3 : ℝ) ^ d → c = 0 ∧ d = 0) ∧
  (Real.exp (1 * Real.log 2) = 2 ∧ Real.exp (1 * Real.log 3) = 3 ∧
   Real.exp (2 * Real.log 2) = 4 ∧ Real.exp (2 * Real.log 3) = 9)

theorem target_lemma : lemma_four_exponentials_rank1_dependent_counterexample_spec := by
  constructor
  · have hnat (a b : ℕ) (he : 2^a = 3^b) : a = 0 ∧ b = 0 := by
      cases a with
      | zero =>
        refine ⟨rfl,?_⟩
        by_contra hb
        have ht : 1 < (3:ℕ)^b := one_lt_pow₀ (by decide : 1 < (3:ℕ)) hb
        rw [←he,pow_zero] at ht
        exact (lt_irrefl _) ht
      | succ a =>
        have hd : 2 ∣ (2:ℕ)^(a+1) := ⟨2^a, by rw [pow_succ,mul_comm]⟩
        rw [he] at hd
        exact ((by decide : ¬ 2 ∣ (3:ℕ)) (Nat.prime_two.dvd_of_dvd_pow hd)).elim
    have hpos (c d : ℤ) (hc : 0 ≤ c) (hd : 0 ≤ d)
        (h : (2:ℝ)^c = (3:ℝ)^d) : c = 0 ∧ d = 0 := by
      lift c to ℕ using hc
      lift d to ℕ using hd
      rw [zpow_natCast,zpow_natCast] at h
      have h' : (2:ℕ)^c = (3:ℕ)^d := by exact_mod_cast h
      obtain ⟨rfl,rfl⟩ := hnat c d h'
      exact ⟨rfl,rfl⟩
    intro c d h
    have hs : 0 ≤ c ↔ 0 ≤ d := by
      rw [← one_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2),h,
        one_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<3)]
    by_cases hc : 0 ≤ c
    · exact hpos c d hc (hs.mp hc) h
    · have hd : ¬ 0 ≤ d := fun hh => hc (hs.mpr hh)
      have he : (2:ℝ)^(-c) = (3:ℝ)^(-d) := by simp only [zpow_neg,h]
      obtain ⟨hz,hz'⟩ := hpos (-c) (-d) (by omega) (by omega) he
      exact ⟨by omega,by omega⟩
  · have h₂ := Real.exp_log (show (0:ℝ)<2 by norm_num)
    have h₃ := Real.exp_log (show (0:ℝ)<3 by norm_num)
    rw [one_mul, one_mul, two_mul, two_mul, Real.exp_add, Real.exp_add,h₂,h₃]
    norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

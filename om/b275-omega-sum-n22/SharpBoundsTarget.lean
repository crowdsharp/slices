/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/om/b275-omega-sum-n22/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SharpBounds

/-- Summatory Distinct Prime Factors Σ_{k=1}^{22} ω(k) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.Icc 1 22, ((k.primeFactors).card : ℝ))

theorem target_bound : target_pred 30 := by
  unfold target_pred
  have h : (∑ k ∈ Finset.Icc 1 22, (k.primeFactors).card) = 30 := by
    have hs : Finset.Icc (1 : ℕ) 22 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22} := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    have h1 : (Nat.primeFactors 1).card = 0 := by simp
    have h2 : (Nat.primeFactors 2).card = 1 := by
      change (Nat.primeFactors (2)).card = 1
      rw [(by decide : Nat.Prime 2).primeFactors] <;> decide
    have h3 : (Nat.primeFactors 3).card = 1 := by
      change (Nat.primeFactors (3)).card = 1
      rw [(by decide : Nat.Prime 3).primeFactors] <;> decide
    have h4 : (Nat.primeFactors 4).card = 1 := by
      change (Nat.primeFactors (2 ^ 2)).card = 1
      rw [Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 2)] <;> decide
    have h5 : (Nat.primeFactors 5).card = 1 := by
      change (Nat.primeFactors (5)).card = 1
      rw [(by decide : Nat.Prime 5).primeFactors] <;> decide
    have h6 : (Nat.primeFactors 6).card = 2 := by
      change (Nat.primeFactors (2 * 3)).card = 2
      rw [Nat.primeFactors_mul (by decide) (by decide), (by decide : Nat.Prime 2).primeFactors, (by decide : Nat.Prime 3).primeFactors] <;> decide
    have h7 : (Nat.primeFactors 7).card = 1 := by
      change (Nat.primeFactors (7)).card = 1
      rw [(by decide : Nat.Prime 7).primeFactors] <;> decide
    have h8 : (Nat.primeFactors 8).card = 1 := by
      change (Nat.primeFactors (2 ^ 3)).card = 1
      rw [Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 2)] <;> decide
    have h9 : (Nat.primeFactors 9).card = 1 := by
      change (Nat.primeFactors (3 ^ 2)).card = 1
      rw [Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 3)] <;> decide
    have h10 : (Nat.primeFactors 10).card = 2 := by
      change (Nat.primeFactors (2 * 5)).card = 2
      rw [Nat.primeFactors_mul (by decide) (by decide), (by decide : Nat.Prime 2).primeFactors, (by decide : Nat.Prime 5).primeFactors] <;> decide
    have h11 : (Nat.primeFactors 11).card = 1 := by
      change (Nat.primeFactors (11)).card = 1
      rw [(by decide : Nat.Prime 11).primeFactors] <;> decide
    have h12 : (Nat.primeFactors 12).card = 2 := by
      change (Nat.primeFactors (2 ^ 2 * 3)).card = 2
      rw [Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 2), (by decide : Nat.Prime 3).primeFactors] <;> decide
    have h13 : (Nat.primeFactors 13).card = 1 := by
      change (Nat.primeFactors (13)).card = 1
      rw [(by decide : Nat.Prime 13).primeFactors] <;> decide
    have h14 : (Nat.primeFactors 14).card = 2 := by
      change (Nat.primeFactors (2 * 7)).card = 2
      rw [Nat.primeFactors_mul (by decide) (by decide), (by decide : Nat.Prime 2).primeFactors, (by decide : Nat.Prime 7).primeFactors] <;> decide
    have h15 : (Nat.primeFactors 15).card = 2 := by
      change (Nat.primeFactors (3 * 5)).card = 2
      rw [Nat.primeFactors_mul (by decide) (by decide), (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 5).primeFactors] <;> decide
    have h16 : (Nat.primeFactors 16).card = 1 := by
      change (Nat.primeFactors (2 ^ 4)).card = 1
      rw [Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 2)] <;> decide
    have h17 : (Nat.primeFactors 17).card = 1 := by
      change (Nat.primeFactors (17)).card = 1
      rw [(by decide : Nat.Prime 17).primeFactors] <;> decide
    have h18 : (Nat.primeFactors 18).card = 2 := by
      change (Nat.primeFactors (2 * 3 ^ 2)).card = 2
      rw [Nat.primeFactors_mul (by decide) (by decide), (by decide : Nat.Prime 2).primeFactors, Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 3)] <;> decide
    have h19 : (Nat.primeFactors 19).card = 1 := by
      change (Nat.primeFactors (19)).card = 1
      rw [(by decide : Nat.Prime 19).primeFactors] <;> decide
    have h20 : (Nat.primeFactors 20).card = 2 := by
      change (Nat.primeFactors (2 ^ 2 * 5)).card = 2
      rw [Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 2), (by decide : Nat.Prime 5).primeFactors] <;> decide
    have h21 : (Nat.primeFactors 21).card = 2 := by
      change (Nat.primeFactors (3 * 7)).card = 2
      rw [Nat.primeFactors_mul (by decide) (by decide), (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 7).primeFactors] <;> decide
    have h22 : (Nat.primeFactors 22).card = 2 := by
      change (Nat.primeFactors (2 * 11)).card = 2
      rw [Nat.primeFactors_mul (by decide) (by decide), (by decide : Nat.Prime 2).primeFactors, (by decide : Nat.Prime 11).primeFactors] <;> decide
    rw [hs]
    norm_num [Finset.sum_insert, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22]
  rw [← Nat.cast_sum, h] <;> norm_num

#print axioms target_bound

end SharpBounds

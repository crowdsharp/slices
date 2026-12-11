/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_multinom4_le_256n/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Bounds

namespace CrowdSharp.Lemmas

/-- 4-Multinomial ≤ 256^n -/
noncomputable def lemma_w13_multinom4_le_256n_spec : Prop :=
  ∀ n : ℕ, ((Nat.factorial (4 * n)) : ℝ) / (((Nat.factorial n) : ℝ) ^ 4) ≤ (256 : ℝ) ^ n

private theorem multinomial_split (n : ℕ) :
    (Nat.factorial (4 * n) : ℝ) / (Nat.factorial n : ℝ) ^ 4 =
      (Nat.choose (4 * n) (2 * n) : ℝ) * (Nat.choose (2 * n) n : ℝ) ^ 2 := by
  have hA := Nat.choose_mul_factorial_mul_factorial (show 2 * n ≤ 4 * n by omega)
  rw [show 4 * n - 2 * n = 2 * n by omega] at hA
  have hB := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at hB
  have hAr :
      (Nat.choose (4 * n) (2 * n) : ℝ) * (Nat.factorial (2 * n) : ℝ) *
        (Nat.factorial (2 * n) : ℝ) = (Nat.factorial (4 * n) : ℝ) := by
    exact_mod_cast hA
  have hBr :
      (Nat.choose (2 * n) n : ℝ) * (Nat.factorial n : ℝ) *
        (Nat.factorial n : ℝ) = (Nat.factorial (2 * n) : ℝ) := by
    exact_mod_cast hB
  apply (div_eq_iff (by positivity)).2
  calc
    (Nat.factorial (4 * n) : ℝ) = _ := hAr.symm
    _ = _ := by rw [← hBr]; ring

theorem target_lemma : lemma_w13_multinom4_le_256n_spec := by
  intro n
  rw [multinomial_split]
  have hA : (Nat.choose (4 * n) (2 * n) : ℝ) ≤ (2 : ℝ) ^ (4 * n) := by
    exact_mod_cast Nat.choose_le_two_pow (4 * n) (2 * n)
  have hB : (Nat.choose (2 * n) n : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
    exact_mod_cast Nat.choose_le_two_pow (2 * n) n
  calc
    _ ≤ (2 : ℝ) ^ (4 * n) * ((2 : ℝ) ^ (2 * n)) ^ 2 :=
      mul_le_mul hA (pow_le_pow_left₀ (by positivity) hB 2) (by positivity) (by positivity)
    _ = (256 : ℝ) ^ n := by
      rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num]
      simp only [← pow_mul, ← pow_add]
      congr 1
      omega

#print axioms target_lemma

end CrowdSharp.Lemmas

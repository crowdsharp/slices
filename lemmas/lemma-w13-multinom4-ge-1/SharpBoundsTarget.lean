/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_multinom4_ge_1/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Bounds

namespace CrowdSharp.Lemmas

/-- 4-Multinomial ≥ 1 -/
noncomputable def lemma_w13_multinom4_ge_1_spec : Prop :=
  ∀ n : ℕ, 1 ≤ ((Nat.factorial (4 * n)) : ℝ) / (((Nat.factorial n) : ℝ) ^ 4)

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

theorem target_lemma : lemma_w13_multinom4_ge_1_spec := by
  intro n
  rw [multinomial_split]
  have hA : (1 : ℝ) ≤ (Nat.choose (4 * n) (2 * n) : ℝ) := by
    have h : 1 ≤ Nat.choose (4 * n) (2 * n) :=
      Nat.succ_le_of_lt (Nat.choose_pos (by omega))
    exact_mod_cast h
  have hB : (1 : ℝ) ≤ (Nat.choose (2 * n) n : ℝ) := by
    have h : 1 ≤ Nat.choose (2 * n) n :=
      Nat.succ_le_of_lt (Nat.choose_pos (by omega))
    exact_mod_cast h
  calc
    (1 : ℝ) = 1 * 1 ^ 2 := by norm_num
    _ ≤ _ := mul_le_mul hA (pow_le_pow_left₀ (by norm_num) hB 2) (by positivity) (by positivity)

#print axioms target_lemma

end CrowdSharp.Lemmas

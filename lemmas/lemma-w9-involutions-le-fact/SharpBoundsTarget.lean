/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w9_involutions_le_fact/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CrowdSharp.Lemmas

/-- Involutions Subset of Symmetric Group I_n ≤ n!. -/
noncomputable def lemma_w9_involutions_le_fact_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range (n / 2 + 1), Nat.factorial n / (Nat.factorial (n - 2 * k) * 2 ^ k * Nat.factorial k) ≤ Nat.factorial n

private theorem finite_geometric_half (m : ℕ) :
    (∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1)) + (1 / 2 : ℝ) ^ m = 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    norm_num only [Nat.succ_eq_add_one, pow_succ] at *
    linarith

theorem target_lemma : lemma_w9_involutions_le_fact_spec := by
  intro n
  let m := n / 2
  let a (k : ℕ) := Nat.factorial n /
    (Nat.factorial (n - 2 * k) * 2 ^ k * Nat.factorial k)
  let d (k : ℕ) := Nat.factorial (n - 2 * k) * 2 ^ k * Nat.factorial k
  have fac (j : ℕ) : 1 ≤ Nat.factorial j := Nat.factorial_pos j
  have dbound (k : ℕ) : 2 ^ k ≤ d k := by
    unfold d
    have h := Nat.mul_le_mul (Nat.mul_le_mul (fac (n - 2 * k)) (show (2 : ℕ) ^ k ≤ 2 ^ k by rfl)) (fac k)
    simpa only [one_mul, mul_one] using h
  have dbefore (k : ℕ) (hk : k < m) : 2 ^ (k + 1) ≤ d k := by
    have h2 : 2 ≤ n - 2 * k := by dsimp [m] at hk; omega
    have hf : 2 ≤ Nat.factorial (n - 2 * k) :=
      (show 2 = Nat.factorial 2 by decide) ▸ Nat.factorial_le h2
    unfold d
    have h := Nat.mul_le_mul (Nat.mul_le_mul hf (show (2 : ℕ) ^ k ≤ 2 ^ k by rfl)) (fac k)
    simpa only [mul_one, pow_succ, mul_comm (2 : ℕ) (2 ^ k)] using h
  have term (k j : ℕ) (hk : 2 ^ j ≤ d k) :
      (a k : ℝ) ≤ (Nat.factorial n : ℝ) * (1 / 2 : ℝ) ^ j := by
    have hd : (2 : ℝ) ^ j ≤ (d k : ℝ) := by exact_mod_cast hk
    calc
      _ ≤ (Nat.factorial n : ℝ) / (d k : ℝ) := Nat.cast_div_le
      _ ≤ (Nat.factorial n : ℝ) / (2 : ℝ) ^ j :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hd
      _ = _ := by simp [div_eq_mul_inv, inv_pow]
  change (∑ k ∈ Finset.range (m + 1), a k) ≤ Nat.factorial n
  rw [Finset.sum_range_succ]
  have hs : (∑ k ∈ Finset.range m, (a k : ℝ)) + (a m : ℝ) ≤ Nat.factorial n := by
    calc
      _ ≤ (∑ k ∈ Finset.range m, (Nat.factorial n : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) +
          (Nat.factorial n : ℝ) * (1 / 2 : ℝ) ^ m := by
        apply add_le_add _ (term m m (dbound m))
        exact Finset.sum_le_sum fun k hk => term k (k + 1) (dbefore k (Finset.mem_range.mp hk))
      _ = _ := by
        rw [← Finset.mul_sum, ← mul_add, finite_geometric_half, mul_one]
  rw [← Nat.cast_sum, ← Nat.cast_add] at hs
  exact_mod_cast hs

#print axioms target_lemma

end CrowdSharp.Lemmas

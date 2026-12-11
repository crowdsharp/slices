/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_centered_hex_ge_n/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Centered Hexagonal Numbers H_c(n) Sum ≥ n -/
noncomputable def lemma_w13_centered_hex_ge_n_spec : Prop :=
  ∀ n : ℕ, (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, (3 * (k : ℝ) * ((k : ℝ) - 1) + 1)

private theorem centered_sum (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (3 * (k : ℝ) * ((k : ℝ) - 1) + 1)) = (n : ℝ) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hn : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hs, Finset.sum_insert hn, ih]
    push_cast
    ring

theorem target_lemma : lemma_w13_centered_hex_ge_n_spec := by
  intro n
  rw [centered_sum]
  cases n with
  | zero => norm_num
  | succ n =>
    have h : (1 : ℝ) ≤ (Nat.succ n : ℕ) := by exact_mod_cast Nat.succ_pos n
    have hh : (0 : ℝ) ≤ (Nat.succ n : ℕ) := by positivity
    have hs : (1 : ℝ) ≤ ((Nat.succ n : ℕ) : ℝ) ^ 2 := by simpa using (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hh).2 h
    nlinarith [mul_nonneg hh (sub_nonneg.mpr hs)]

#print axioms target_lemma

end CrowdSharp.Lemmas

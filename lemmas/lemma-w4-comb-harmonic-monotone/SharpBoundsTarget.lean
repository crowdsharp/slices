/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w4_comb_harmonic_monotone/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Strict Monotonicity of Harmonic Numbers H_n < H_{n+1}. -/
noncomputable def lemma_w4_comb_harmonic_monotone_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) < ∑ k ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / (k : ℝ)

private theorem harmonic_step (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / (k : ℝ)) =
      (1 : ℝ) / ((n + 1 : ℕ) : ℝ) + ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
  have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ Finset.Icc 1 n := by
    intro h
    have := (Finset.mem_Icc.mp h).2
    omega
  rw [hset, Finset.sum_insert hnot]

theorem target_lemma : lemma_w4_comb_harmonic_monotone_spec := by
  intro n
  rw [harmonic_step n]
  have hpositive : (0 : ℝ) < (1 : ℝ) / ((n + 1 : ℕ) : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
  exact lt_add_of_pos_left _ hpositive

#print axioms target_lemma

end CrowdSharp.Lemmas

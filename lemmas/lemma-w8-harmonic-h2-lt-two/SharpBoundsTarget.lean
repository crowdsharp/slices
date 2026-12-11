/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w8_harmonic_h2_lt_two/ -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Basel Telescoping Upper Bound H_n^(2) < 2. -/
noncomputable def lemma_w8_harmonic_h2_lt_two_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 2) < 2

theorem target_lemma : lemma_w8_harmonic_h2_lt_two_spec := by
  intro n
  by_cases hn : 1 ≤ n
  · have hi : insert 1 (Finset.Ioc 1 n) = Finset.Icc 1 n := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Ioc, Finset.mem_Icc]
      omega
    rw [← hi, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, one_pow, div_one, one_div]
    have hb := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 1) (n := n) (by decide) hn
    have hp : 0 < (n : ℝ)⁻¹ :=
      inv_pos.mpr (by exact_mod_cast (show 0 < n by omega))
    norm_num at hb
    linarith only [hb, hp]
  · have hz : n = 0 := by omega
    subst n
    norm_num

#print axioms target_lemma

end CrowdSharp.Lemmas

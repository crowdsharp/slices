/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w11_log_fact_le_n_log_n/ -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

namespace CrowdSharp.Lemmas

/-- Trivial Sorting Entropy Ceiling ln(n!) ≤ n ln n. -/
noncomputable def lemma_w11_log_fact_le_n_log_n_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ)

theorem target_lemma : lemma_w11_log_fact_le_n_log_n_spec := by
  intro n hn
  calc
    _ ≤ ∑ _ ∈ Finset.Icc 1 n, Real.log (n : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
      have hkpos : 0 < k := by omega
      exact Real.log_le_log (by exact_mod_cast hkpos) (by exact_mod_cast hk₂)
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]

#print axioms target_lemma

end CrowdSharp.Lemmas

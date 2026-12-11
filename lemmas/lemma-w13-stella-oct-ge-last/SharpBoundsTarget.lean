/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_stella_oct_ge_last/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Stella Octangula Numbers SO(n) Sum ≥ Last Term -/
noncomputable def lemma_w13_stella_oct_ge_last_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → ((n : ℝ) * (2 * (n : ℝ) ^ 2 - 1)) ≤ ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) * (2 * (k : ℝ) ^ 2 - 1))

private theorem term_ge_one {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) ≤ (k : ℝ) * (2 * (k : ℝ) ^ 2 - 1) := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 ≤ 2 * (k : ℝ) ^ 2 - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (k : ℝ) + 1 by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) h0]

theorem target_lemma : lemma_w13_stella_oct_ge_last_spec := by
  intro n hn
  apply Finset.single_le_sum (s := Finset.Icc 1 n) (f := fun k : ℕ => (k : ℝ) * (2 * (k : ℝ) ^ 2 - 1)) (a := n)
  · intro k hk
    exact le_trans (by norm_num) (term_ge_one (Finset.mem_Icc.mp hk).1)
  · exact Finset.mem_Icc.mpr ⟨hn, le_rfl⟩

#print axioms target_lemma

end CrowdSharp.Lemmas

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_johnson_k4_edges_nonneg/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- Johnson Graph J(n, 4) Edge Count ≥ 0 -/
noncomputable def lemma_w16_johnson_k4_edges_nonneg_spec : Prop :=
  ∀ n : ℕ, 5 ≤ n → 0 ≤ (2 * ((n : ℝ) - 4) * ((Nat.choose n 4) : ℝ))

private theorem edge_formula_ge_ten (n : ℕ) (hn : 5 ≤ n) :
    (10 : ℝ) ≤ 2 * ((n : ℝ) - 4) * (Nat.choose n 4 : ℝ) := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (5 : ℕ) ≤ Nat.choose n 4 :=
    (show (5 : ℕ) = Nat.choose 5 4 from rfl).le.trans (Nat.choose_le_choose 4 hn)
  have hc' : (5 : ℝ) ≤ (Nat.choose n 4 : ℝ) := by exact_mod_cast hc
  calc
    (10 : ℝ) = 2 * 1 * 5 := by norm_num
    _ ≤ _ := mul_le_mul (by linarith) hc' (by norm_num) (by linarith)
theorem target_lemma : lemma_w16_johnson_k4_edges_nonneg_spec := by
  intro n hn
  exact le_trans (by norm_num : (0 : ℝ) ≤ 10) (edge_formula_ge_ten n hn)

#print axioms target_lemma

end CrowdSharp.Lemmas

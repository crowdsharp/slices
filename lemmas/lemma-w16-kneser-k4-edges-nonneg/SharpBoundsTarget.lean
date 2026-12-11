/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_kneser_k4_edges_nonneg/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Kneser Graph KG(n, 4) Edge Count ≥ 0 -/
noncomputable def lemma_w16_kneser_k4_edges_nonneg_spec : Prop :=
  ∀ n : ℕ, 8 ≤ n → 0 ≤ (((Nat.choose n 4) : ℝ) * ((Nat.choose (n - 4) 4) : ℝ) / 2)

private theorem index_ge_thirty_five (n : ℕ) (hn : 8 ≤ n) :
    (35 : ℝ) ≤ (Nat.choose n 4 : ℝ) * (Nat.choose (n - 4) 4 : ℝ) / 2 := by
  have ha : (70 : ℕ) ≤ Nat.choose n 4 :=
    (show (70 : ℕ) = Nat.choose 8 4 by rfl).le.trans (Nat.choose_le_choose 4 hn)
  have hb : 1 ≤ Nat.choose (n - 4) 4 := Nat.choose_pos (by omega)
  have ha' : (70 : ℝ) ≤ (Nat.choose n 4 : ℝ) := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ (Nat.choose (n - 4) 4 : ℝ) := by exact_mod_cast hb
  have h := mul_le_mul ha' hb' (by norm_num : (0 : ℝ) ≤ 1)
    (le_trans (by norm_num) ha')
  linarith
theorem target_lemma : lemma_w16_kneser_k4_edges_nonneg_spec := by
  intro n hn
  exact le_trans (by norm_num : (0 : ℝ) ≤ 35) (index_ge_thirty_five n hn)

#print axioms target_lemma

end CrowdSharp.Lemmas

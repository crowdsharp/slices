/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lem_b63_submodular_exp_decay/ -/

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Cast.Order.Basic

namespace CrowdSharp.Lemmas

/-- Submodular Greedy Exponential Decay Lemma: (1 - 1/k)^k ≤ 1/e -/
noncomputable def lem_b63_submodular_exp_decay_spec : Prop :=
  ∀ k : ℕ, 1 ≤ k → (1 - 1 / (k : ℝ)) ^ k ≤ Real.exp (-1)

theorem target_lemma : lem_b63_submodular_exp_decay_spec := by
  intro k hk
  exact Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast hk : (1 : ℝ) ≤ (k : ℝ))

#print axioms target_lemma

end CrowdSharp.Lemmas

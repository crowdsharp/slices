/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_cantelli_lt_cheb/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Cantelli < Chebyshev -/
noncomputable def lemma_w13_cantelli_lt_cheb_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (1 : ℝ) / (1 + (n : ℝ) ^ 2) < (1 : ℝ) / ((n : ℝ) ^ 2)

theorem target_lemma : lemma_w13_cantelli_lt_cheb_spec := by
  intro n hn
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)

#print axioms target_lemma

end CrowdSharp.Lemmas

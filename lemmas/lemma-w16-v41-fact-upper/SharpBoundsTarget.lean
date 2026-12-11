/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_v41_fact_upper/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace CrowdSharp.Lemmas

/-- v_41(n!) ≤ n -/
noncomputable def lemma_w16_v41_fact_upper_spec : Prop :=
  ∀ n : ℕ, ((padicValNat 41 (Nat.factorial n)) : ℝ) ≤ (n : ℝ)

private instance primeForValuation : Fact (Nat.Prime 41) := ⟨by decide⟩

theorem target_lemma : lemma_w16_v41_fact_upper_spec := by
  intro n
  rw [padicValNat, Nat.fst_maxPowDvdDiv]
  exact_mod_cast multiplicity_factorial_le 41 n

#print axioms target_lemma

end CrowdSharp.Lemmas

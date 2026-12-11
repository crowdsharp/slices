/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_sum_sigma4_mono/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CrowdSharp.Lemmas

/-- Σ σ_4(k) Monotonicity -/
noncomputable def lemma_w16_sum_sigma4_mono_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ Nat.divisors k, ((d : ℝ) ^ 4) ≤ ∑ k ∈ Finset.Icc 1 (n + 1), ∑ d ∈ Nat.divisors k, ((d : ℝ) ^ 4)

theorem target_lemma : lemma_w16_sum_sigma4_mono_spec := by
  intro n
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => Finset.sum_nonneg (fun d _ => by positivity))
  intro k hk
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ _)⟩

#print axioms target_lemma

end CrowdSharp.Lemmas

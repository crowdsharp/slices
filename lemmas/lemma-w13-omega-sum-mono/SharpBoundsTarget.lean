/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_omega_sum_mono/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CrowdSharp.Lemmas

/-- Σ ω(n) Monotonicity -/
noncomputable def lemma_w13_omega_sum_mono_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ((k.primeFactors).card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (n + 1), ((k.primeFactors).card : ℝ)

theorem target_lemma : lemma_w13_omega_sum_mono_spec := by
  intro n
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => by positivity)
  intro k hk
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ _)⟩

#print axioms target_lemma

end CrowdSharp.Lemmas

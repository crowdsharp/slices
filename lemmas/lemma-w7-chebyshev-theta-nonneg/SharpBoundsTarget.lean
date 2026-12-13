import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CrowdSharp.Lemmas

/-- Chebyshev First Function Non-Negativity ϑ(N) ≥ 0. -/
noncomputable def lemma_w7_chebyshev_theta_nonneg_spec : Prop :=
  ∀ N : ℕ, 0 ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 N), Real.log (p : ℝ)

theorem target_lemma : lemma_w7_chebyshev_theta_nonneg_spec := by
  intro N
  apply Finset.sum_nonneg
  intro p hp
  have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  exact Real.log_nonneg (by exact_mod_cast hp1)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

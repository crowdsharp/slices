import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CrowdSharp.Lemmas

/-- Mertens First Sum Non-Negativity ∑_{p≤N} (ln p)/p ≥ 0. -/
noncomputable def lemma_w7_mertens_first_nonneg_spec : Prop :=
  ∀ N : ℕ, 0 ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 N), Real.log (p : ℝ) / (p : ℝ)

theorem target_lemma : lemma_w7_mertens_first_nonneg_spec := by
  intro N
  apply Finset.sum_nonneg
  intro p hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  exact div_nonneg (Real.log_nonneg hp1) (Nat.cast_nonneg p)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

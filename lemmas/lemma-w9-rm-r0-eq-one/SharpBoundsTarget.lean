import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CrowdSharp.Lemmas

/-- Zero-Order Reed–Muller Repetition Dimension k(0, m) = 1. -/
noncomputable def lemma_w9_rm_r0_eq_one_spec : Prop :=
  ∀ m : ℕ, ∑ i ∈ Finset.range 1, Nat.choose m i = 1

theorem target_lemma : lemma_w9_rm_r0_eq_one_spec := by
  intro m
  simp [Finset.sum_range_one]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CrowdSharp.Lemmas

/-- Reed–Muller Dimension Ceiling k(r, m) ≤ 2^m. -/
noncomputable def lemma_w9_rm_le_2m_spec : Prop :=
  ∀ r m : ℕ, r ≤ m → ∑ i ∈ Finset.range (r + 1), Nat.choose m i ≤ 2 ^ m

theorem target_lemma : lemma_w9_rm_le_2m_spec := by
  intro r m h
  rw [← Nat.sum_range_choose]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

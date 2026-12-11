import Mathlib.Data.Nat.Choose.Sum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Sauer–Shelah Pascal-Triangle Inductive Split Inequality (`lemma-sauer-pascal-induction-step`): Combines the projected family bound at (n−1, d) and twin-fiber bound at (n−1, d−1) via Pascal's identity C(n−1, k) + C(n−1, k−1) = C(n, k). -/
def lemma_sauer_pascal_induction_step_spec : Prop :=
  ∀ (m d a b : ℕ),
    1 ≤ d →
    a ≤ (∑ k ∈ Finset.range (d + 1), Nat.choose m k) →
    b ≤ (∑ k ∈ Finset.range d, Nat.choose m k) →
    a + b ≤ ∑ k ∈ Finset.range (d + 1), Nat.choose (m + 1) k

theorem target_lemma : lemma_sauer_pascal_induction_step_spec := by
  intro m d a b _ ha hb
  apply (Nat.add_le_add ha hb).trans_eq
  rw [Finset.sum_range_succ' (f:=fun k => (m+1).choose k)]
  simp only [Nat.choose_succ_succ,Finset.sum_add_distrib,Nat.choose_zero_right]
  rw [Finset.sum_range_succ' (f:=fun k => m.choose k)]
  simp only [Nat.choose_zero_right,Nat.succ_eq_add_one]
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

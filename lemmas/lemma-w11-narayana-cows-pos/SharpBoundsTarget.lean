import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CrowdSharp.Lemmas

/-- Narayana's Cows Sequence Positivity ≥ 1. -/
noncomputable def lemma_w11_narayana_cows_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ ∑ b ∈ Finset.range (n / 3 + 1), Nat.choose (n - 2 * b) b

theorem target_lemma : lemma_w11_narayana_cows_pos_spec := by
  intro n
  have h := Finset.single_le_sum (s := Finset.range (n / 3 + 1))
    (f := fun b => Nat.choose (n - 2*b) b) (fun _ _ => Nat.zero_le _)
    (show 0 ∈ Finset.range (n / 3 + 1) by simp)
  simpa using h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

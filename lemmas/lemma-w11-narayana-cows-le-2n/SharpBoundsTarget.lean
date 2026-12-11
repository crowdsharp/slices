import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CrowdSharp.Lemmas

/-- Narayana's Cows Dominated by All Compositions ≤ 2^n. -/
noncomputable def lemma_w11_narayana_cows_le_2n_spec : Prop :=
  ∀ n : ℕ, ∑ b ∈ Finset.range (n / 3 + 1), Nat.choose (n - 2 * b) b ≤ 2 ^ n

theorem target_lemma : lemma_w11_narayana_cows_le_2n_spec := by
  intro n
  calc
    _ ≤ ∑ b ∈ Finset.range (n/3+1), Nat.choose n b :=
      Finset.sum_le_sum fun b _ => Nat.choose_le_choose b (Nat.sub_le _ _)
    _ ≤ ∑ b ∈ Finset.range (n+1), Nat.choose n b :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
    _ = _ := Nat.sum_range_choose n

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

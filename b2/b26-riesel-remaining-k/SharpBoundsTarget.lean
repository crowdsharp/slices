import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ S : Finset ℕ, S.card ≤ 42 → (∀ k ∈ S, k < 509203) →
    ((S.filter (fun k => ∀ n : ℕ, 1 ≤ n → ¬ Nat.Prime (k * 2 ^ n - 1))).card : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (42) := by
  refine ⟨by norm_num,?_⟩
  intro S h _
  exact_mod_cast le_trans (Finset.card_filter_le S _) h
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

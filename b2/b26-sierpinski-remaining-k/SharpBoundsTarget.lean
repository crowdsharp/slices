import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧ (({10223, 21181, 22699, 24737, 55459} : Finset ℕ).filter (fun k => ∀ n : ℕ, 1 ≤ n → ¬ Nat.Prime (k * 2 ^ n + 1))).card ≤ Nat.floor C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (5) := by
  refine ⟨by norm_num,?_⟩
  have H := Finset.card_filter_le ({10223,21181,22699,24737,55459} : Finset ℕ)
    (fun k => ∀ n : ℕ, 1 ≤ n → ¬ Nat.Prime (k*2^n+1))
  exact le_trans H (by norm_num)
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Exact diagonal lower bound `J_{s,k}(X) ≥ C · X^s` (`C = 1` exact via `x = y`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (X s k : ℕ), 1 ≤ X → 1 ≤ s → 1 ≤ k →
    C * ((X : ℝ) ^ s) ≤
      (((Finset.univ : Finset ((Fin s → Fin X) × (Fin s → Fin X))).filter
        (fun p => ∀ j ∈ Finset.Icc 1 k,
          (∑ i : Fin s, (p.1 i).1 ^ j) = (∑ i : Fin s, (p.2 i).1 ^ j))).card : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro X s k _ _ _
  let T := (Finset.univ : Finset ((Fin s → Fin X) × (Fin s → Fin X))).filter
    (fun p => ∀ j ∈ Finset.Icc 1 k,
      (∑ i : Fin s, (p.1 i).1 ^ j) = (∑ i : Fin s, (p.2 i).1 ^ j))
  have h : (Finset.univ : Finset (Fin s → Fin X)).card ≤ T.card :=
    Finset.card_le_card_of_injOn (fun x => (x,x))
      (fun x _ => by simp [T]) (fun _ _ _ _ e => congrArg Prod.fst e)
  simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin] at h
  simpa only [one_mul,Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr h
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

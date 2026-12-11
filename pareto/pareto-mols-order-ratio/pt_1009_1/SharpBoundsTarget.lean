import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: MOLS Completeness Frontier: Order n vs. Ratio N(n) / (n - 1) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 0 < y ∧ y ≤ 1 ∧ ∃ (n k : ℕ) (L : Fin k → Fin n → Fin n → Fin n), 3 ≤ n ∧ 1 ≤ k ∧ x ≤ (n : ℝ) ∧ y ≤ (k : ℝ) / ((n - 1 : ℕ) : ℝ) ∧ (∀ r i, Function.Bijective (L r i)) ∧ (∀ r j, Function.Bijective (fun i => L r i j)) ∧ (∀ r s, r ≠ s → Function.Bijective (fun p : Fin n × Fin n => (L r p.1 p.2, L s p.1 p.2)))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private def coordinate : Fin 1009 ≃ ZMod 1009 := (ZMod.finEquiv 1009).toEquiv
private def slope (r : Fin 1008) : ZMod 1009 := (r.val + 1 : ℕ)

private theorem slope_val (r : Fin 1008) : (slope r).val = r.val + 1 :=
  ZMod.val_natCast_of_lt (by omega)

private theorem slope_ne_zero (r : Fin 1008) : slope r ≠ 0 := by
  intro h
  have g := congrArg ZMod.val h
  rw [slope_val, ZMod.val_zero] at g
  omega

private theorem slope_inj : Function.Injective slope := by
  intro a b h
  have g := congrArg ZMod.val h
  rw [slope_val, slope_val] at g
  exact Fin.ext (by omega)

private def square (r : Fin 1008) (i j : Fin 1009) : Fin 1009 :=
  coordinate.symm (coordinate i + slope r * coordinate j)

private theorem square_eq {r : Fin 1008} {i j k l : Fin 1009}
    (h : square r i j = square r k l) :
    coordinate i + slope r * coordinate j = coordinate k + slope r * coordinate l :=
  coordinate.symm.injective h

theorem target_point : pareto_pred (1009) (1) := by
  refine ⟨by norm_num, by norm_num, le_rfl, 1009, 1008, square, by decide, by decide,
    le_rfl, by norm_num, ?_, ?_, ?_⟩
  · intro r i
    apply Finite.injective_iff_bijective.mp
    intro j l h
    exact coordinate.injective ((mul_right_inj' (slope_ne_zero r)).mp
      (add_left_cancel (square_eq h)))
  · intro r j
    apply Finite.injective_iff_bijective.mp
    intro i k h
    exact coordinate.injective (add_right_cancel (square_eq h))
  · intro r s hrs
    apply Finite.injective_iff_bijective.mp
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have hr := square_eq (Prod.mk.inj h).1
    have hs := square_eq (Prod.mk.inj h).2
    have hz : (slope r - slope s) * (coordinate j - coordinate l) = 0 := by
      linear_combination hr - hs
    have hj := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
      (sub_ne_zero.mpr (fun e => hrs (slope_inj e))))
    rw [hj] at hr
    exact Prod.ext (coordinate.injective (add_right_cancel hr)) (coordinate.injective hj)

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point

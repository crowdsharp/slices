import Furstenberg23RigidityDag.Specs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace Furstenberg23RigidityDag.RationalSetErgodicZeroOneDichotomyEliminator
open Specs

private theorem rational_invariant (m : ℕ) (hm : 0 < m) (x : ℝ) :
    (∃ q : ℚ, (q : ℝ) = x) ↔ ∃ q : ℚ, (q : ℝ) = mapFractMul m x := by
  let a : ℤ := Int.floor ((m : ℝ) * x)
  have hfloor : mapFractMul m x + (a : ℝ) = (m : ℝ) * x :=
    Int.fract_add_floor ((m : ℝ) * x)
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨(m : ℚ) * q - (a : ℚ), ?_⟩
    push_cast
    rw [hq]
    linear_combination -hfloor
  · rintro ⟨q, hq⟩
    refine ⟨(q + (a : ℚ)) / (m : ℚ), ?_⟩
    push_cast
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    apply (div_eq_iff hmR).mpr
    rw [hq, mul_comm x]
    exact hfloor

theorem rat_set_0_or_1_ergodic_ok : RationalSetErgodicZeroOneDichotomyEliminatorSpec := by
  intro μ ergodic
  let A : Set ℝ := Set.Ico 0 1 ∩ Set.range (fun q : ℚ => (q : ℝ))
  change μ A = 0 ∨ μ A = 1
  apply ergodic A (measurableSet_Ico.inter ((Set.countable_range _).measurableSet))
  intro x hx
  have inv (m : ℕ) (hm : 0 < m) : x ∈ A ↔ mapFractMul m x ∈ A := by
    have hmap : mapFractMul m x ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    change (x ∈ Set.Ico (0 : ℝ) 1 ∧ (∃ q : ℚ, (q : ℝ) = x)) ↔
      (mapFractMul m x ∈ Set.Ico 0 1 ∧ (∃ q : ℚ, (q : ℝ) = mapFractMul m x))
    simpa only [hx, hmap, true_and] using rational_invariant m hm x
  exact ⟨inv 2 (by decide), inv 3 (by decide)⟩

#print axioms rat_set_0_or_1_ergodic_ok
end Furstenberg23RigidityDag.RationalSetErgodicZeroOneDichotomyEliminator

import DvirKakeyaDag.Specs
import Mathlib.Data.Fintype.Card

open scoped BigOperators

namespace DvirKakeyaDag.HomogeneousInterpolationWitness
open DvirKakeyaDag.Specs

theorem homogeneous_interpolation_ok : HomogeneousInterpolationWitnessSpec := by
  classical
  intro q n hq _ K hK
  let M := monomialBox n (q - 1)
  let extend (u : M → ZMod q) (α : Fin n → ℕ) : ZMod q :=
    if h : α ∈ M then u ⟨α, h⟩ else 0
  let evaluate (u : M → ZMod q) (x : K) : ZMod q := evalPoly q n (q - 1) (extend u) x
  have hcard : Fintype.card (K → ZMod q) < Fintype.card (M → ZMod q) := by
    simp only [Fintype.card_fun, Fintype.card_coe, ZMod.card]
    exact pow_lt_pow_right₀ hq.out.one_lt hK
  have collide : ¬ Function.Injective evaluate := fun hi =>
    (not_le_of_gt hcard) (Fintype.card_le_of_injective _ hi)
  obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp collide
  refine ⟨extend (fun α => u α - v α), ?_, ?_⟩
  · by_contra! hz
    apply hne
    funext α
    exact sub_eq_zero.mp (by simpa only [extend, dif_pos α.property] using hz α α.property)
  · intro x hx
    have he : evalPoly q n (q - 1) (extend u) x = evalPoly q n (q - 1) (extend v) x :=
      congrFun huv ⟨x, hx⟩
    calc
      _ = evalPoly q n (q - 1) (extend u) x - evalPoly q n (q - 1) (extend v) x := by
        simp only [evalPoly, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro α hα
        have hmem : α ∈ M := hα
        simp only [extend, dif_pos hmem, sub_mul]
      _ = 0 := sub_eq_zero.mpr he

#print axioms homogeneous_interpolation_ok
end DvirKakeyaDag.HomogeneousInterpolationWitness

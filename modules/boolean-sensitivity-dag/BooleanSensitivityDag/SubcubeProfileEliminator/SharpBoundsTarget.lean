import BooleanSensitivityDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring

namespace BooleanSensitivityDag.SubcubeProfileEliminator
open BooleanSensitivityDag.Specs

private theorem invert {α : Type*} [DecidableEq α] (f : Finset α → ℤ) (U : Finset α) :
    (∑ S ∈ U.powerset, (-1 : ℤ) ^ (U.card - S.card) * (∑ T ∈ S.powerset, f T)) = f U := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a U ha ih =>
    rw [Finset.sum_powerset_insert ha]
    let w (S : Finset α) : ℤ := (-1 : ℤ) ^ (U.card - S.card)
    let L (g : Finset α → ℤ) (S : Finset α) := w S * (∑ T ∈ S.powerset, g T)
    let g (S : Finset α) := f (insert a S)
    have hleft :
        (∑ S ∈ U.powerset, (-1 : ℤ) ^ ((insert a U).card - S.card) *
          (∑ T ∈ S.powerset, f T)) = -(∑ S ∈ U.powerset, L f S) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro S hS
      have hcard := Finset.card_le_card (Finset.mem_powerset.mp hS)
      rw [Finset.card_insert_of_notMem ha,
        show U.card + 1 - S.card = (U.card - S.card) + 1 by omega, pow_succ]
      simp [L, w]
    have hright :
        (∑ S ∈ U.powerset, (-1 : ℤ) ^ ((insert a U).card - (insert a S).card) *
          (∑ T ∈ (insert a S).powerset, f T)) =
          (∑ S ∈ U.powerset, L f S) + (∑ S ∈ U.powerset, L g S) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro S hS
      have has : a ∉ S := fun h => ha ((Finset.mem_powerset.mp hS) h)
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem has,
        Nat.add_sub_add_right, Finset.sum_powerset_insert has]
      simp only [L, w, g, mul_add]
    rw [hleft, hright, neg_add_cancel_left]
    exact ih g

private theorem signedSubsetSum (f : Finset (Fin 14) → ℤ) (U : Finset (Fin 14)) :
    (∑ S ∈ U.powerset, (-1 : ℤ) ^ S.card * mobiusEval f S) = (-1 : ℤ)^U.card * f U := by
  rw [← invert f U, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hc := Finset.card_le_card (Finset.mem_powerset.mp hS)
  have he : U.card = S.card + (U.card - S.card) := by omega
  have hsign : (-1 : ℤ) ^ U.card = (-1 : ℤ)^S.card * (-1 : ℤ)^(U.card-S.card) :=
    (congrArg (fun n : ℕ => (-1 : ℤ)^n) he).trans (pow_add _ _ _)
  have hsq : ((-1 : ℤ)^(U.card-S.card))^2 = 1 := by
    rw [← pow_mul, mul_comm (U.card-S.card) 2, pow_mul]
    norm_num
  change (-1 : ℤ)^S.card * mobiusEval f S =
    (-1 : ℤ)^U.card * ((-1 : ℤ)^(U.card-S.card) * mobiusEval f S)
  rw [hsign]
  calc
    _ = ((-1 : ℤ)^S.card * ((-1 : ℤ)^(U.card-S.card))^2) * mobiusEval f S := by rw [hsq, mul_one]
    _ = _ := by ring

private theorem countSupersets (S : Finset (Fin 14)) (k : ℕ) (hk : k ≤ 14) :
    (((Finset.univ : Finset (Fin 14)).powersetCard k).filter (S ⊆ ·)).card =
      Nat.choose (14-S.card) (14-k) := by
  have hScard : S.card ≤ 14 := (Finset.card_le_card (Finset.subset_univ S)).trans (by simp)
  by_cases hS : S.card ≤ k
  · rw [Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ S) hS]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [show 14-k = (14-S.card) - (k-S.card) by omega, Nat.choose_symm (by omega)]
  · have he : ((Finset.univ : Finset (Fin 14)).powersetCard k).filter (S ⊆ ·) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro U hU hSU
      have hh := (Finset.card_le_card hSU).trans_eq (Finset.mem_powersetCard.mp hU).2
      exact hS hh
    rw [he, Finset.card_empty, Nat.choose_eq_zero_of_lt (by omega)]

theorem subcube_profile_eliminator_ok : SubcubeProfileConstraintSpec := by
  intro f _ hdeg k hk₁ hk₂
  let us := (Finset.univ : Finset (Fin 14)).powersetCard k
  let w (S : Finset (Fin 14)) := (-1 : ℤ) ^ S.card * mobiusEval f S
  have hf (U : Finset (Fin 14)) (hU : U ∈ us) : f U = 0 := by
    by_contra hne
    have hle : U.card ≤ mobiusDegree 14 f :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hcard := (Finset.mem_powersetCard.mp hU).2
    omega
  have hz : (∑ U ∈ us, ∑ S ∈ U.powerset, w S) = 0 := by
    apply Finset.sum_eq_zero
    intro U hU
    dsimp only [w]
    rw [signedSubsetSum, hf U hU, mul_zero]
  have hswap :
      (∑ U ∈ us, ∑ S ∈ U.powerset, w S) =
        ∑ S : Finset (Fin 14), (Nat.choose (14-S.card) (14-k) : ℤ) * w S := calc
      _ = ∑ U ∈ us, ∑ S : Finset (Fin 14), if S ⊆ U then w S else 0 := by
        apply Finset.sum_congr rfl
        intro U _
        rw [← Finset.sum_filter]
        congr 1
        ext S
        simp
      _ = ∑ S : Finset (Fin 14), ∑ U ∈ us, if S ⊆ U then w S else 0 :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro S _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, countSupersets S k hk₂]
  rw [hswap] at hz
  convert hz using 1
  apply Finset.sum_congr rfl
  intro S _
  dsimp [w]
  ring

#print axioms subcube_profile_eliminator_ok
end BooleanSensitivityDag.SubcubeProfileEliminator

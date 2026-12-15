import LovaszLocalLemmaDag.Specs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace LovaszLocalLemmaDag.SubsetConditionalRatioInductionWitness


theorem subset_conditional_lll_ok : LovaszLocalLemmaDag.Specs.SubsetConditionalRatioInductionWitnessSpec := by
  classical
  intro N m P A dep x hP hn hx hind hlocal
  let av (T : Finset (Fin m)) :=
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin N => ∀ j ∈ T, ω ∉ A j), P ω
  let bad (i : Fin m) (T : Finset (Fin m)) :=
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin N => ω ∈ A i ∧ ∀ j ∈ T, ω ∉ A j), P ω
  let w (j : Fin m) := 1 - x j
  have hsplit (i : Fin m) (T : Finset (Fin m)) : av (insert i T) = av T - bad i T := by
    let F := Finset.univ.filter (fun ω : Fin N => ∀ j ∈ T, ω ∉ A j)
    have hf := Finset.sum_filter_add_sum_filter_not F (fun ω => ω ∈ A i) P
    have hb : F.filter (fun ω => ω ∈ A i) =
        Finset.univ.filter (fun ω : Fin N => ω ∈ A i ∧ ∀ j ∈ T, ω ∉ A j) := by
      ext ω
      simp [F, and_comm]
    have hg : F.filter (fun ω => ω ∉ A i) =
        Finset.univ.filter (fun ω : Fin N => ∀ j ∈ insert i T, ω ∉ A j) := by
      ext ω
      simp [F, and_comm]
    rw [hb, hg] at hf
    exact eq_sub_of_add_eq ((add_comm _ _).trans hf)
  have hav (T) : 0 ≤ av T := Finset.sum_nonneg fun ω _ => hP ω
  have hw (j) : 0 ≤ w j := sub_nonneg.mpr (hx j).2.2.le
  have hw1 (j) : w j ≤ 1 := sub_le_self _ (hx j).2.1
  have ratio (S : Finset (Fin m)) : ∀ i ∉ S, bad i S ≤ x i * av S := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro i hi
      let U := S \ dep i
      let V := S ∩ dep i
      have hUS : U ⊆ S := Finset.sdiff_subset
      have hVS : V ⊆ S := Finset.inter_subset_left
      have hVD : V ⊆ dep i := Finset.inter_subset_right
      have hUV : U ∪ V = S := by
        ext j
        simp [U, V]
      have hUd : Disjoint U (dep i) := by
        refine Finset.disjoint_left.mpr ?_
        intro j hj hd
        exact (Finset.mem_sdiff.mp hj).2 hd
      have hext (T : Finset (Fin m)) : T ⊆ V →
          av U * (∏ j ∈ T, w j) ≤ av (U ∪ T) := by
        induction T using Finset.induction_on with
        | empty => simp
        | insert j T hj ihT =>
          intro hsub
          have hjD := hVD (hsub (Finset.mem_insert_self _ _))
          have hjS := hVS (hsub (Finset.mem_insert_self _ _))
          have hTV : T ⊆ V := fun k hk => hsub (Finset.mem_insert_of_mem hk)
          have hjU : j ∉ U := fun h => (Finset.mem_sdiff.mp h).2 hjD
          have hjUT : j ∉ U ∪ T := by simp [hjU, hj]
          have hsmall : U ∪ T ⊂ S :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.union_subset hUS (hTV.trans hVS), fun he => hjUT (he ▸ hjS)⟩
          have hstep := ih _ hsmall j hjUT
          rw [Finset.prod_insert hj, Finset.union_insert, hsplit]
          calc
            _ = w j * (av U * ∏ k ∈ T, w k) := by ring
            _ ≤ w j * av (U ∪ T) := mul_le_mul_of_nonneg_left (ihT hTV) (hw j)
            _ ≤ _ := by dsimp [w]; linarith only [hstep]
      have havUV := hext V (Finset.Subset.refl _)
      rw [hUV] at havUV
      have hpr : (∏ j ∈ dep i, w j) ≤ ∏ j ∈ V, w j :=
        Finset.prod_le_prod_of_subset_of_le_one₀ hVD
          (fun j _ => hw j) (fun j _ _ => hw1 j)
      have hbad : bad i S ≤ bad i U := by
        unfold bad
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => hP ω)
        intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        exact ⟨hω.1, fun j hj => hω.2 j (hUS hj)⟩
      calc
        bad i S ≤ bad i U := hbad
        _ ≤ (∑ ω ∈ A i, P ω) * av U := hind i U (fun h => hi (hUS h)) hUd
        _ ≤ (x i * ∏ j ∈ dep i, w j) * av U :=
          mul_le_mul_of_nonneg_right (hlocal i) (hav U)
        _ ≤ (x i * ∏ j ∈ V, w j) * av U :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpr (hx i).2.1) (hav U)
        _ = x i * (av U * ∏ j ∈ V, w j) := by ring
        _ ≤ x i * av S := mul_le_mul_of_nonneg_left havUV (hx i).2.1
  intro S
  change (∏ j ∈ S, w j) ≤ av S
  induction S using Finset.induction_on with
  | empty => simp [av, hn]
  | insert i T hi ih =>
    have hr := ratio T i hi
    rw [Finset.prod_insert hi, hsplit]
    exact (mul_le_mul_of_nonneg_left ih (hw i)).trans (by dsimp [w]; linarith only [hr])

end LovaszLocalLemmaDag.SubsetConditionalRatioInductionWitness

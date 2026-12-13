import AndrewsCurtisDag.Specs
import Mathlib.Tactic.Group

open scoped Classical

namespace AndrewsCurtisDag.AcMoveReversibilityAndNormalClosureInvarianceAdapter

open AndrewsCurtisDag.Specs

private theorem move_reverse {n : ℕ} {r s : Fin n → FreeGroup (Fin n)} (h : ACMove r s) :
    Relation.ReflTransGen ACMove s r := by
  cases h with
  | inv i =>
    let a := Function.update r i ((r i)⁻¹)
    have he : Function.update a i ((a i)⁻¹) = r := by simp [a]
    change Relation.ReflTransGen ACMove a r
    rw [← he]
    exact Relation.ReflTransGen.single (ACMove.inv a i)
  | mul i j hij =>
    let a := Function.update r i (r i * r j)
    let b := Function.update a j ((a j)⁻¹)
    let c := Function.update b i (b i * b j)
    let d := Function.update c j ((c j)⁻¹)
    have he : d = r := by
      funext x
      by_cases hi : x = i
      · subst x
        simp [d, c, b, a, hij, hij.symm, Function.update_of_ne, mul_assoc]
      · by_cases hj : x = j
        · subst x
          simp [d, c, b, a, hij, hij.symm, Function.update_of_ne]
        · simp [d, c, b, a, hi, hj, Function.update_of_ne]
    have h₁ : ACMove a b := ACMove.inv a j
    have h₂ : ACMove b c := ACMove.mul b i j hij
    have h₃ : ACMove c d := ACMove.inv c j
    have hrev : Relation.ReflTransGen ACMove a d :=
      ((Relation.ReflTransGen.single h₁).tail h₂).tail h₃
    rw [he] at hrev
    exact hrev
  | conj i g =>
    let a := Function.update r i (g * r i * g⁻¹)
    have helem : g⁻¹ * (g * r i * g⁻¹) * g = r i := by group
    have he : Function.update a i (g⁻¹ * (a i) * (g⁻¹)⁻¹) = r := by simp [a, helem]
    change Relation.ReflTransGen ACMove a r
    rw [← he]
    exact Relation.ReflTransGen.single (ACMove.conj a i g⁻¹)

private theorem update_closure_le {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (i : Fin n)
    (g : FreeGroup (Fin n)) (hg : g ∈ Subgroup.normalClosure (Set.range r)) :
    Subgroup.normalClosure (Set.range (Function.update r i g)) ≤
      Subgroup.normalClosure (Set.range r) := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨j, rfl⟩
  change Function.update r i g j ∈ Subgroup.normalClosure (Set.range r)
  by_cases he : j = i
  · subst j
    simpa only [Function.update_self] using hg
  · rw [Function.update_of_ne he]
    exact Subgroup.subset_normalClosure (Set.mem_range_self j)

private theorem move_closure_le {n : ℕ} {r s : Fin n → FreeGroup (Fin n)} (h : ACMove r s) :
    Subgroup.normalClosure (Set.range s) ≤ Subgroup.normalClosure (Set.range r) := by
  have hr (i : Fin n) : r i ∈ Subgroup.normalClosure (Set.range r) :=
    Subgroup.subset_normalClosure (Set.mem_range_self i)
  cases h with
  | inv i => exact update_closure_le r i _ (Subgroup.inv_mem _ (hr i))
  | mul i j _ => exact update_closure_le r i _ (Subgroup.mul_mem _ (hr i) (hr j))
  | conj i g =>
    exact update_closure_le r i _ ((inferInstance : (Subgroup.normalClosure (Set.range r)).Normal).conj_mem _ (hr i) g)

private theorem moves_closure_le {n : ℕ} {r s : Fin n → FreeGroup (Fin n)}
    (h : Relation.ReflTransGen ACMove r s) :
    Subgroup.normalClosure (Set.range s) ≤ Subgroup.normalClosure (Set.range r) := by
  induction h with
  | refl => exact le_rfl
  | tail _ hm ih => exact (move_closure_le hm).trans ih
theorem ac_move_rev_normclosure_ok : AndrewsCurtisDag.Specs.AcMoveReversibilityAndNormalClosureInvarianceAdapterSpec := by
  constructor
  · intro n r s h
    exact move_reverse h
  · intro n r s h
    exact le_antisymm (moves_closure_le (move_reverse h)) (move_closure_le h)

end AndrewsCurtisDag.AcMoveReversibilityAndNormalClosureInvarianceAdapter

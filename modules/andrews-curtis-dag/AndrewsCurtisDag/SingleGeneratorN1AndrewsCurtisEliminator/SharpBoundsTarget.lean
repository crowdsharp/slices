import AndrewsCurtisDag.Specs
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

open scoped Classical

namespace AndrewsCurtisDag.SingleGeneratorN1AndrewsCurtisEliminator

open AndrewsCurtisDag.Specs

theorem n1_andrews_curtis_ok : AndrewsCurtisDag.Specs.SingleGeneratorN1AndrewsCurtisEliminatorSpec := by
  intro r htop
  let e : FreeGroup (Fin 1) ≃* Multiplicative ℤ := FreeGroup.mulEquivIntOfUnique
  let H : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (e (r 0))
  let : H.Normal := ⟨fun x hx g => by simpa [mul_comm g x, mul_assoc] using hx⟩
  have hle : Subgroup.normalClosure (Set.range r) ≤ H.comap e.toMonoidHom := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst i
    exact Subgroup.mem_zpowers_iff.mpr ⟨1, by simp⟩
  have hx : e (FreeGroup.of (0 : Fin 1)) ∈ H := by
    apply hle
    rw [htop]
    exact Subgroup.mem_top _
  have hgen : (e (FreeGroup.of (0 : Fin 1))).toAdd = 1 := by
    simp [e, FreeGroup.mulEquivIntOfUnique, FreeGroup.equivIntOfUnique]
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hm' : m * (e (r 0)).toAdd = 1 := by
    have h := congrArg Multiplicative.toAdd hm
    change m * (e (r 0)).toAdd = (e (FreeGroup.of (0 : Fin 1))).toAdd at h
    simpa only [hgen] using h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm _ _ |>.trans hm') with hp | hn
  · have he : r = fun i => FreeGroup.of i := by
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst i
      apply e.injective
      exact Multiplicative.toAdd.injective (hp.trans hgen.symm)
    rw [he]
  · have he : Function.update r 0 ((r 0)⁻¹) = fun i => FreeGroup.of i := by
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst i
      rw [Function.update_self]
      apply e.injective
      apply Multiplicative.toAdd.injective
      rw [map_inv]
      change -(e (r 0)).toAdd = (e (FreeGroup.of (0 : Fin 1))).toAdd
      rw [hn, hgen, neg_neg]
    rw [← he]
    exact Relation.ReflTransGen.single (ACMove.inv r 0)

end AndrewsCurtisDag.SingleGeneratorN1AndrewsCurtisEliminator

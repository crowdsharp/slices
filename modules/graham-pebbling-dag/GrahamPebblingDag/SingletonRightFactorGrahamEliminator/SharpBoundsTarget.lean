import GrahamPebblingDag.Specs
import Mathlib.Data.Fintype.BigOperators

namespace GrahamPebblingDag.SingletonRightFactorGrahamEliminator

open Specs

private theorem positive_bound {V : Type} [Fintype V] (r : V) {a : V → V → Prop} {P : ℕ}
    (hp : IsPebblingBound a P) : 1 ≤ P := by
  by_contra! h
  have hz : P = 0 := by omega
  obtain ⟨g, hreach, hg⟩ := hp (fun _ => 0) r (by simp [hz])
  cases hreach with
  | refl => simp at hg
  | step f g h u v huv hf hg hgh => simp at hf

private theorem reindex {V W : Type} {a : V → V → Prop} {b : W → W → Prop} (e : V ≃ W)
    (he : ∀ u v, a u v → b (e u) (e v)) {f g : V → ℕ} (h : PebReach a f g) :
    PebReach b (fun x => f (e.symm x)) (fun x => g (e.symm x)) := by
  classical
  induction h with
  | refl => exact PebReach.refl _
  | step f g h u v huv hu hgu _ ih =>
    refine PebReach.step _ _ _ (e u) (e v) (he u v huv) (by simpa) ?_ ih
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    simp only [Equiv.symm_apply_apply]
    have compare (z : V) (s t : ℕ) : (if e y = e z then s else t) =
        (if y = z then s else t) := by
      by_cases hz : y = z
      · have hez := congrArg (fun x => e x) hz
        simp [hz, hez]
      · have hez : e y ≠ e z := fun h => hz (e.injective h)
        simp only [if_neg hez, if_neg hz]
    rw [compare u, compare v]
    exact hgu y

theorem n1_singleton_graham_ok : SingletonRightFactorGrahamEliminatorSpec := by
  intro m PG PH adjG adjH _ hg hh f r hf
  let e : Fin m ≃ Fin m × Fin 1 :=
    ⟨fun i => (i, 0), Prod.fst, fun _ => rfl, fun _ => Prod.ext rfl (Subsingleton.elim _ _)⟩
  have hpos := positive_bound (0 : Fin 1) hh
  have hsmall : PG ≤ PG * PH := by simpa using Nat.mul_le_mul_left PG hpos
  have hsum : (∑ z, f (e z)) = (∑ z, f z) := Equiv.sum_comp e f
  obtain ⟨g, hreach, hroot⟩ := hg (fun z => f (e z)) (e.symm r) (hsum.symm ▸ hsmall.trans hf)
  refine ⟨fun z => g (e.symm z), ?_, hroot⟩
  have hmap (u v : Fin m) (h : adjG u v = true) :
      ((e u).2 = (e v).2 ∧ adjG (e u).1 (e v).1 = true) ∨
        ((e u).1 = (e v).1 ∧ adjH (e u).2 (e v).2 = true) := Or.inl ⟨rfl, h⟩
  have hlift := reindex (b := fun (x y : Fin m × Fin 1) =>
    (x.2 = y.2 ∧ adjG x.1 y.1 = true) ∨ (x.1 = y.1 ∧ adjH x.2 y.2 = true)) e hmap hreach
  have heq : (fun z => f (e (e.symm z))) = f := funext fun z => by simp
  rw [heq] at hlift
  exact hlift

#print axioms n1_singleton_graham_ok

end GrahamPebblingDag.SingletonRightFactorGrahamEliminator

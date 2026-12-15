import CapSetBaseDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

namespace CapSetBaseDag.FiberThreeSliceCapSetAdapter

open CapSetBaseDag.Specs
open scoped BigOperators

theorem fiber_three_slice_cap_set_ok : FiberThreeSliceCapSetAdapterSpec := by
  classical
  intro h n A hn hA
  obtain _ | n := n
  · omega
  let lastColor (x : Fin (n + 1) → Fin 3) (_ : Fin 1) := x (Fin.last n)
  have hf (p : Fin n → Fin 3) :
      (A.filter fun x => Fin.init x = p).card ≤ 2 := by
    let B := A.filter fun x => Fin.init x = p
    have liftInj : Set.InjOn lastColor ↑B := by
      intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp (show x ∈ B from hx)).2
      have hy' := (Finset.mem_filter.mp (show y ∈ B from hy)).2
      have hl : x (Fin.last n) = y (Fin.last n) := congrFun hxy 0
      rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, hx', hy', hl]
    have hCap : IsCapSet 1 (B.image lastColor) := by
      intro x hx y hy z hz hAdd
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨haA, haP⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbA, hbP⟩ := Finset.mem_filter.mp hb
      obtain ⟨hcA, hcP⟩ := Finset.mem_filter.mp hc
      have hSum (i : Fin (n + 1)) : a i + b i + c i = 0 := by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact hAdd 0
        · change Fin.init a j + Fin.init b j + Fin.init c j = 0
          rw [haP, hbP, hcP]
          exact (show ∀ u : Fin 3, u + u + u = 0 by decide) (p j)
      obtain ⟨rfl, rfl⟩ := hA a haA b hbA c hcA hSum
      exact ⟨rfl, rfl⟩
    exact (Finset.card_image_of_injOn liftInj).ge.trans (h.1 _ hCap)
  rw [Nat.add_sub_cancel, Finset.card_eq_sum_card_fiberwise
    (f := fun x => Fin.init x) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  calc
    _ ≤ ∑ _p : Fin n → Fin 3, 2 := Finset.sum_le_sum (fun p _ => hf p)
    _ = 2 * 3 ^ n := by simp [Nat.mul_comm]

end CapSetBaseDag.FiberThreeSliceCapSetAdapter

#print axioms CapSetBaseDag.FiberThreeSliceCapSetAdapter.fiber_three_slice_cap_set_ok

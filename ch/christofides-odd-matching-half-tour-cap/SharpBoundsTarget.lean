import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Christofides–Serdyukov Minimum Perfect-Matching-to-Cycle Ratio (cost(M*) / cost(Tour) ≤ C = 1/2) (`christofides-odd-matching-half-tour-cap`):
    Exact sharp constant C = 1/2 bounding minimum perfect matching weight by half of any cyclic tour. -/
def ChristofidesOddMatchingHalfTourCapBound (C : ℝ) : Prop :=
  (1 / 2 : ℝ) ≤ C ∧
  ∀ (k : ℕ) (d : Fin (2 * (k + 1)) → Fin (2 * (k + 1)) → ℝ) (cyc : Equiv.Perm (Fin (2 * (k + 1)))),
    (∀ u v : Fin (2 * (k + 1)), 0 ≤ d u v ∧ d u v = d v u) →
    (∀ u v w : Fin (2 * (k + 1)), d u w ≤ d u v + d v w) →
    ∃ (eL eR : Fin (k + 1) → Fin (2 * (k + 1))),
      (∀ r : Fin (k + 1), eL r ≠ eR r) ∧
      (∀ r s : Fin (k + 1), r ≠ s → eL r ≠ eL s ∧ eL r ≠ eR s ∧ eR r ≠ eR s) ∧
      (∑ r : Fin (k + 1), d (eL r) (eR r)) ≤
        C * (∑ i : Fin (2 * (k + 1)),
          d (cyc i) (cyc ⟨(i.val + 1) % (2 * (k + 1)), Nat.mod_lt _ (by omega)⟩))

end SharpBounds

namespace SharpBounds
private theorem partition : ∀ (k : ℕ) (w : Fin (2 * (k + 1)) → ℝ),
    let Meven := ∑ r : Fin (k + 1), w ⟨2 * r.val, by omega⟩
    let Modd  := ∑ r : Fin (k + 1), w ⟨2 * r.val + 1, by omega⟩
    Meven + Modd = (∑ i : Fin (2 * (k + 1)), w i) ∧
    (Meven ≤ (1 / 2 : ℝ) * (∑ i : Fin (2 * (k + 1)), w i) ∨
     Modd  ≤ (1 / 2 : ℝ) * (∑ i : Fin (2 * (k + 1)), w i)) := by
  intro k w
  let l := k+1
  let ev (r : Fin l) : Fin (2*(k+1)) := ⟨2*r.val,by dsimp [l] at *; omega⟩
  let od (r : Fin l) : Fin (2*(k+1)) := ⟨2*r.val+1,by dsimp [l] at *; omega⟩
  let e : Fin l ⊕ Fin l ≃ Fin (2*(k+1)) :=
    { toFun := Sum.elim ev od
      invFun := fun i => if i.val%2=0 then Sum.inl ⟨i.val/2,by dsimp [l]; omega⟩ else Sum.inr ⟨i.val/2,by dsimp [l]; omega⟩
      left_inv := by
        rintro (r|r) <;> simp [ev,od,Fin.ext_iff] <;> omega
      right_inv := by
        intro i
        by_cases h : i.val%2=0 <;> simp only [h,if_true,if_false,Sum.elim_inl,Sum.elim_inr] <;> apply Fin.ext <;> dsimp [ev,od] <;> omega }
  have eqn := e.sum_comp w
  rw [Fintype.sum_sum_type] at eqn
  change (∑ r, w (ev r))+(∑ r, w (od r)) = (∑ i, w i) at eqn
  change _ ∧ _
  refine ⟨eqn,?_⟩
  change (∑ r, w (ev r))≤1/2*(∑ i, w i) ∨ (∑ r, w (od r))≤1/2*(∑ i, w i)
  by_contra! h
  linarith
theorem target_bound : ChristofidesOddMatchingHalfTourCapBound (1 / 2) := by
  refine ⟨le_rfl,?_⟩
  intro k d cyc _ _
  let N := 2*(k+1)
  let npos : 0<N := by dsimp [N]; omega
  let E (r : Fin (k+1)) : Fin (2*(k+1)) := ⟨2*r.val,by omega⟩
  let O (r : Fin (k+1)) : Fin (2*(k+1)) := ⟨2*r.val+1,by omega⟩
  let next (i : Fin (2*(k+1))) : Fin (2*(k+1)) := ⟨(i.val+1)%N,Nat.mod_lt _ npos⟩
  let w (i : Fin (2*(k+1))) := d (cyc i) (cyc (next i))
  have shift (r : Fin (k+1)) : next (E r)=O r := by
    apply Fin.ext
    change (2*r.val+1)%N=_
    rw [Nat.mod_eq_of_lt (by dsimp [N]; omega)]
  have injE : Function.Injective E := fun r s h => Fin.ext (by have := congrArg Fin.val h; dsimp [E] at this; omega)
  have injO : Function.Injective O := fun r s h => Fin.ext (by have := congrArg Fin.val h; dsimp [O] at this; omega)
  have eo (r s : Fin (k+1)) : E r ≠ O s := by
    intro h
    have := congrArg Fin.val h
    dsimp [E,O] at this
    omega
  let wrap (r : Fin (k+1)) : Fin (k+1) := ⟨(r.val+1)%(k+1),Nat.mod_lt _ (by omega)⟩
  have wrapInj : Function.Injective wrap := by
    intro r s h
    have eqn := congrArg Fin.val h
    dsimp [wrap] at eqn
    by_cases hr : r.val+1<k+1 <;> by_cases ht : s.val+1<k+1
    all_goals first | rw [Nat.mod_eq_of_lt hr] at eqn | rw [show r.val+1=k+1 by omega,Nat.mod_self] at eqn
    all_goals first | rw [Nat.mod_eq_of_lt ht] at eqn | rw [show s.val+1=k+1 by omega,Nat.mod_self] at eqn
    all_goals apply Fin.ext; omega
  have shiftO (r : Fin (k+1)) : next (O r)=E (wrap r) := by
    apply Fin.ext
    change (2*r.val+1+1)%N=2*((r.val+1)%(k+1))
    by_cases hr : r.val+1<k+1
    · rw [Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt (by dsimp [N]; omega)]
      omega
    · have e : r.val+1=k+1 := by omega
      rw [e,Nat.mod_self,show 2*r.val+1+1=N by dsimp [N]; omega,Nat.mod_self, Nat.mul_zero]
  rcases (partition k w).2 with low | low
  · refine ⟨fun r => cyc (E r),fun r => cyc (O r),fun r => cyc.injective.ne (eo r r),?_,?_⟩
    · intro r s h
      exact ⟨cyc.injective.ne (injE.ne h),cyc.injective.ne (eo r s),cyc.injective.ne (injO.ne h)⟩
    · change (∑ r,w (E r))≤1/2*(∑ i,w i) at low
      simpa only [w,shift] using low
  · refine ⟨fun r => cyc (O r),fun r => cyc (E (wrap r)),fun r => cyc.injective.ne (eo (wrap r) r).symm,?_,?_⟩
    · intro r s h
      exact ⟨cyc.injective.ne (injO.ne h),cyc.injective.ne (eo _ _).symm,cyc.injective.ne (injE.ne (wrapInj.ne h))⟩
    · change (∑ r,w (O r))≤1/2*(∑ i,w i) at low
      simpa only [w,shiftO] using low
end SharpBounds

#print axioms SharpBounds.target_bound

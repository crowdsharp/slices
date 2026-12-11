import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Even-Cycle Alternating Matching Decomposition (min(cost(M_even), cost(M_odd)) ≤ (1/2) cost(Cycle)) (`lemma-even-cycle-two-matching-partition`): Partitions the 2k edges of a cyclic order into its k even-indexed edges and k odd-indexed edges, proving the lighter perfect matching costs at most half the cycle weight. -/
def lemma_even_cycle_two_matching_partition_spec : Prop :=
  ∀ (k : ℕ) (w : Fin (2 * (k + 1)) → ℝ),
    let Meven := ∑ r : Fin (k + 1), w ⟨2 * r.val, by omega⟩
    let Modd  := ∑ r : Fin (k + 1), w ⟨2 * r.val + 1, by omega⟩
    Meven + Modd = (∑ i : Fin (2 * (k + 1)), w i) ∧
    (Meven ≤ (1 / 2 : ℝ) * (∑ i : Fin (2 * (k + 1)), w i) ∨
     Modd  ≤ (1 / 2 : ℝ) * (∑ i : Fin (2 * (k + 1)), w i))

theorem target_lemma : lemma_even_cycle_two_matching_partition_spec := by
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

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

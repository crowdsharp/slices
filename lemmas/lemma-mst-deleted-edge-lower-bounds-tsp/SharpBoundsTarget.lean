import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Metric TSP Relaxation Lemma: Removing One Tour Edge Gives a Spanning Path of Cost ≤ (1 − 1/n) OPT_TSP (`lemma-mst-deleted-edge-lower-bounds-tsp`): By averaging, the heaviest edge of an n-edge tour has weight ≥ W_tour / n, so deleting it yields a spanning tree (Hamiltonian path) of weight ≤ ((n − 1)/n) W_tour < W_tour. -/
def lemma_mst_deleted_edge_lower_bounds_tsp_spec : Prop :=
  ∀ (n : ℕ) (w : Fin (n + 1) → ℝ),
    ∃ i_max : Fin (n + 1),
      (∑ i ∈ Finset.univ.erase i_max, w i) ≤ (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * (∑ i : Fin (n + 1), w i))

theorem target_lemma : lemma_mst_deleted_edge_lower_bounds_tsp_spec := by
  intro n w
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  refine ⟨i,?_⟩
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j hj => hmax j hj)
  have bound : (∑ j, w j)≤((n:ℝ)+1)*w i := by simpa using hsum
  have erase := Finset.sum_erase_add (s:=Finset.univ) w hi
  have pos : 0<(n:ℝ)+1 := by positivity
  rw [Nat.cast_add_one,div_mul_eq_mul_div,le_div_iff₀ pos]
  have recomb := congrArg (fun t : ℝ => (n:ℝ)*t) erase
  nlinarith only [bound,erase,recomb]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

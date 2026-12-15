import GilbertPollakSteinerDag.Specs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace GilbertPollakSteinerDag.ZeroSteinerAndTwoTerminalsGilbertPollakEliminator

open Specs

private abbrev SortedEdge (V : Type*) [LT V] := {q : V × V // q.1 < q.2}

private def edgeGraph {V : Type*} [LinearOrder V] (s : Finset (SortedEdge V)) :
    SimpleGraph V where
  Adj a b := ∃ e ∈ s, (e.val.1 = a ∧ e.val.2 = b) ∨ (e.val.1 = b ∧ e.val.2 = a)
  symm := ⟨by
    rintro a b ⟨e, he, h⟩
    exact ⟨e, he, h.symm⟩⟩
  loopless := ⟨by
    rintro a ⟨e, _, h | h⟩ <;> exact (ne_of_lt e.property) (h.1.trans h.2.symm)⟩

private theorem euclid_eq_dist (a b : Fin 2 → ℝ) :
    euclidDist2 a b =
      dist (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 b) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [euclidDist2, Real.dist_eq, sq_abs]

private noncomputable def edgeWeight {V : Type*} (pt : V → Fin 2 → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => euclidDist2 (pt x) (pt y), by
    intro x y
    change euclidDist2 (pt x) (pt y) = euclidDist2 (pt y) (pt x)
    rw [euclid_eq_dist, euclid_eq_dist, dist_comm]⟩

private theorem dist_le_walk_sum {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (pt : V → Fin 2 → ℝ) {a b : V} (w : G.Walk a b) (hw : w.IsTrail) :
    euclidDist2 (pt a) (pt b) ≤ ∑ e ∈ w.edges.toFinset, edgeWeight pt e := by
  induction w with
  | nil => simp [euclidDist2]
  | @cons x y z h w ih =>
    obtain ⟨ht, hn⟩ := (SimpleGraph.Walk.isTrail_cons h w).mp hw
    rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons, Finset.sum_insert]
    · have htt : euclidDist2 (pt x) (pt z) ≤
          euclidDist2 (pt x) (pt y) + euclidDist2 (pt y) (pt z) := by
        simp only [euclid_eq_dist]
        apply dist_triangle
      exact htt.trans (add_le_add le_rfl (ih ht))
    · simpa using hn

private theorem dist_le_edge_sum {V : Type*} [LinearOrder V]
    (s : Finset (SortedEdge V)) (pt : V → Fin 2 → ℝ) {a b : V}
    (h : Relation.ReflTransGen (edgeGraph s).Adj a b) :
    euclidDist2 (pt a) (pt b) ≤ ∑ e ∈ s, euclidDist2 (pt e.val.1) (pt e.val.2) := by
  classical
  obtain ⟨w⟩ := ((edgeGraph s).reachable_iff_reflTransGen a b).mpr h
  let path := w.toPath
  let imageEdge : SortedEdge V → Sym2 V := fun e => s(e.val.1, e.val.2)
  have hi : Function.Injective imageEdge := by
    intro e f hef
    rcases Sym2.eq_iff.mp hef with h | h
    · exact Subtype.ext (Prod.ext h.1 h.2)
    · have ef := e.property
      rw [h.1, h.2] at ef
      exact False.elim ((asymm f.property) ef)
  have hs : path.val.edges.toFinset ⊆ s.image imageEdge := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      have hm : s(x, y) ∈ path.val.edges := List.mem_toFinset.mp he
      obtain ⟨f, hf, hxy | hyx⟩ := path.val.adj_of_mem_edges hm
      · exact Finset.mem_image.mpr ⟨f, hf, Sym2.eq_iff.mpr (Or.inl hxy)⟩
      · exact Finset.mem_image.mpr ⟨f, hf, Sym2.eq_iff.mpr (Or.inr hyx)⟩
  calc
    _ ≤ ∑ e ∈ path.val.edges.toFinset, edgeWeight pt e :=
      dist_le_walk_sum pt path.val path.property.isTrail
    _ ≤ ∑ e ∈ s.image imageEdge, edgeWeight pt e := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hs
      intro e _ _
      induction e using Sym2.ind with
      | h x y => exact Real.sqrt_nonneg _
    _ = _ := Finset.sum_image (fun _ _ _ _ h => hi h)

private theorem sqrt_ratio_le_one : Real.sqrt 3 / 2 ≤ 1 := by
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  norm_num
  exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩

theorem k0_n2_gilbert_pollak_ok :
    ZeroSteinerAndTwoTerminalsGilbertPollakEliminatorSpec := by
  intro n k X pt s _ hcases hpt hconnect
  rcases hcases with rfl | rfl
  · have hpt' (i : Fin n) : pt i = X i := hpt i i rfl
    refine ⟨s, fun i j => hconnect i j i j rfl rfl, ?_⟩
    simp only [hpt']
    exact mul_le_of_le_one_left (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
      sqrt_ratio_le_one
  · let u : Fin (2 + k) := ⟨0, by omega⟩
    let v : Fin (2 + k) := ⟨1, by omega⟩
    let e : SortedEdge (Fin 2) := ⟨(0, 1), by decide⟩
    have h := dist_le_edge_sum s pt (a := u) (b := v)
      (hconnect 0 1 u v rfl rfl)
    rw [hpt 0 u rfl, hpt 1 v rfl] at h
    refine ⟨{e}, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · exact .refl
      · exact .single ⟨e, Finset.mem_singleton_self _, Or.inl ⟨rfl, rfl⟩⟩
      · exact .single ⟨e, Finset.mem_singleton_self _, Or.inr ⟨rfl, rfl⟩⟩
      · exact .refl
    · rw [Finset.sum_singleton]
      change (Real.sqrt 3 / 2) * euclidDist2 (X 0) (X 1) ≤ _
      have hn : 0 ≤ euclidDist2 (X 0) (X 1) := Real.sqrt_nonneg _
      exact (mul_le_of_le_one_left hn sqrt_ratio_le_one).trans h

#print axioms k0_n2_gilbert_pollak_ok

end GilbertPollakSteinerDag.ZeroSteinerAndTwoTerminalsGilbertPollakEliminator

import GrahamPollakDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
namespace GrahamPollakDag.QuadraticEdgeIdentityAdapter
open GrahamPollakDag.Specs
theorem quadratic_edge_identity_ok : QuadraticEdgeIdentityAdapterSpec := by
  intro n m A B h x
  let edge := fun (r : Fin m) (u v : Fin n) => u ∈ A r ∧ v ∈ B r
  let w := fun (r : Fin m) (u v : Fin n) => if edge r u v then x u * x v else 0
  have hdir (r : Fin m) :
      (∑ u : Fin n, ∑ v : Fin n, w r u v) =
        (∑ u ∈ A r, x u) * (∑ v ∈ B r, x v) := by
    have hrow (u : Fin n) :
        (∑ v : Fin n, w r u v) = if u ∈ A r then x u * (∑ v ∈ B r, x v) else 0 := by
      by_cases hu : u ∈ A r
      · simp only [w, edge, hu, true_and, ite_true, Finset.mul_sum]
        rw [← Finset.sum_filter]
        simp
      · simp [w, edge, hu]
    simp_rw [hrow]
    rw [← Finset.sum_filter, Finset.sum_mul]
    simp
  have hcoeff (u v : Fin n) :
      (∑ r : Fin m, (w r u v + w r v u)) = if u = v then 0 else x u * x v := by
    by_cases huv : u = v
    · subst v
      rw [if_pos rfl]
      apply Finset.sum_eq_zero
      intro r _
      have hn : ¬ (u ∈ A r ∧ u ∈ B r) :=
        fun hp => Finset.disjoint_left.mp (h.1 r) hp.1 hp.2
      simp [w, edge, hn]
    · rw [if_neg huv]
      have hcount : (Finset.univ.filter (fun r => edge r u v ∨ edge r v u)).card = 1 := by
        rcases lt_or_gt_of_ne huv with hlt | hlt
        · exact h.2 u v hlt
        · simpa only [edge, or_comm] using h.2 v u hlt
      have hpair (r : Fin m) : w r u v + w r v u =
          if edge r u v ∨ edge r v u then x u * x v else 0 := by
        by_cases h₁ : edge r u v
        · by_cases h₂ : edge r v u
          · exact False.elim (Finset.disjoint_left.mp (h.1 r) h₁.1 h₂.2)
          · simp [w, h₁, h₂]
        · by_cases h₂ : edge r v u <;> simp [w, h₁, h₂, mul_comm]
      simp_rw [hpair]
      rw [← Finset.sum_filter]
      simp [hcount]
  have hsides :
      (∑ u : Fin n, ∑ v : Fin n, ∑ r : Fin m, (w r u v + w r v u)) =
      2 * (∑ r : Fin m, (∑ u ∈ A r, x u) * (∑ v ∈ B r, x v)) := by
    calc
      _ = ∑ u : Fin n, ∑ r : Fin m, ∑ v : Fin n, (w r u v + w r v u) := by
        apply Finset.sum_congr rfl
        intro u _
        exact Finset.sum_comm
      _ = ∑ r : Fin m, ∑ u : Fin n, ∑ v : Fin n, (w r u v + w r v u) := Finset.sum_comm
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        have hrev : (∑ u : Fin n, ∑ v : Fin n, w r v u) =
            (∑ u ∈ A r, x u) * (∑ v ∈ B r, x v) := Finset.sum_comm.trans (hdir r)
        simp_rw [Finset.sum_add_distrib]
        rw [hdir, hrev]
        ring
  calc
    _ = ∑ u : Fin n, ∑ v : Fin n, x u * x v := by
      rw [pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    _ = ∑ u : Fin n, ∑ v : Fin n,
        ((if u = v then (x u) ^ 2 else 0) + ∑ r : Fin m, (w r u v + w r v u)) := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      rw [hcoeff]
      by_cases huv : u = v
      · subst v
        simp [pow_two]
      · simp [huv]
    _ = _ := by
      rw [Finset.sum_congr rfl (fun u _ => Finset.sum_add_distrib), Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [hsides]
#print axioms quadratic_edge_identity_ok
end GrahamPollakDag.QuadraticEdgeIdentityAdapter

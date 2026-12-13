import BorsukDim4PartitionDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace BorsukDim4PartitionDag.PlanarEmbeddedSubsetFivePiecesEliminator

open Specs

private theorem component_le_total (x y : Fin 4 → ℝ) (j : Fin 4) :
    (x j - y j) ^ 2 ≤ ∑ i : Fin 4, (x i - y i) ^ 2 :=
  Finset.single_le_sum (fun i _ => sq_nonneg (x i - y i)) (Finset.mem_univ j)

private noncomputable def half (a x : ℝ) : Fin 2 := if x ≤ a + 1/2 then 0 else 1

private theorem half_square {a x y : ℝ} (hx : a ≤ x ∧ x ≤ a + 1)
    (hy : a ≤ y ∧ y ≤ a + 1) (h : half a x = half a y) : (x-y)^2 ≤ 1/4 := by
  have hbounds : -(1/2 : ℝ) ≤ x-y ∧ x-y ≤ 1/2 := by
    unfold half at h
    split_ifs at h <;> norm_num at h <;> constructor <;> linarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr hbounds.1) (sub_nonneg.mpr hbounds.2)]

theorem planar_subset_borsuk4_ok : PlanarEmbeddedSubsetFivePiecesEliminatorSpec := by
  classical
  intro X hdiam hplane
  by_cases hn : X.Nonempty
  · obtain ⟨p, hp⟩ := hn
    let a (j : Fin 4) := sInf ((fun x : Fin 4 → ℝ => x j) '' X)
    have hbox (j : Fin 4) (x : Fin 4 → ℝ) (hx : x ∈ X) :
        a j ≤ x j ∧ x j ≤ a j + 1 := by
      have habs (y : Fin 4 → ℝ) (hy : y ∈ X) : x j - 1 ≤ y j := by
        have hh := (component_le_total x y j).trans (hdiam x hx y hy)
        nlinarith only [hh, sq_nonneg (x j - y j - 1)]
      have hnon : ((fun y : Fin 4 → ℝ => y j) '' X).Nonempty := ⟨p j, ⟨p, hp, rfl⟩⟩
      have hlow : ∀ z ∈ ((fun y : Fin 4 → ℝ => y j) '' X), x j - 1 ≤ z := by
        rintro z ⟨y, hy, rfl⟩
        exact habs y hy
      refine ⟨csInf_le ⟨x j - 1, hlow⟩ ⟨x, hx, rfl⟩, ?_⟩
      have := le_csInf hnon hlow
      change x j - 1 ≤ a j at this
      linarith
    let part (x : Fin 4 → ℝ) : Fin 5 :=
      (finProdFinEquiv (half (a 0) (x 0), half (a 1) (x 1))).castLE (by decide)
    refine ⟨3/4, part, by norm_num, ?_⟩
    intro x hx y hy he
    have hpair : (half (a 0) (x 0), half (a 1) (x 1)) =
        (half (a 0) (y 0), half (a 1) (y 1)) :=
      finProdFinEquiv.injective (Fin.castLE_injective _ he)
    have hxy₀ := half_square (hbox 0 x hx) (hbox 0 y hy) (congrArg Prod.fst hpair)
    have hxy₁ := half_square (hbox 1 x hx) (hbox 1 y hy) (congrArg Prod.snd hpair)
    obtain ⟨hx₂, hx₃⟩ := hplane x hx
    obtain ⟨hy₂, hy₃⟩ := hplane y hy
    have hs : (∑ j : Fin 4, (x j - y j) ^ 2) = (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
      simp [Fin.sum_univ_succ, hx₂, hx₃, hy₂, hy₃]
    rw [hs]
    linarith
  · refine ⟨0, fun _ => 0, by norm_num, ?_⟩
    intro x hx
    exact (hn ⟨x, hx⟩).elim

#print axioms planar_subset_borsuk4_ok

end BorsukDim4PartitionDag.PlanarEmbeddedSubsetFivePiecesEliminator

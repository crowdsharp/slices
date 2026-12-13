import MoserWormCoverDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace MoserWormCoverDag.HalfRadiusSquareUniversalWormCoverWitness


theorem area_one_universal_worm_ok : MoserWormCoverDag.Specs.HalfRadiusSquareUniversalWormCoverWitnessSpec := by
  classical
  let K := Set.Icc (0 : Fin 2 → ℝ) 1
  have hK : MeasureTheory.volume K = 1 := by
    simp [K, Real.volume_Icc_pi]
  refine ⟨K, convex_Icc _ _, by simp [hK], by simp [hK], ?_⟩
  intro m w hw
  let X (k : ℕ) (c : Fin 2) : ℝ := if h : k < m + 1 then w ⟨k, h⟩ c else 0
  have hX (k : Fin (m + 1)) (c : Fin 2) : X k.val c = w k c := by
    simp only [X, dite_eq_left k.isLt]
  have hstep (j : Fin m) (c : Fin 2) :
      |X (j.val + 1) c - X j.val c| ≤
        Real.sqrt ((w j.succ 0 - w j.castSucc 0)^2 + (w j.succ 1 - w j.castSucc 1)^2) := by
    change |X j.succ.val c - X j.castSucc.val c| ≤ _
    rw [hX, hX, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    revert c
    exact Fin.forall_fin_two.mpr ⟨le_add_of_nonneg_right (sq_nonneg _), le_add_of_nonneg_left (sq_nonneg _)⟩
  have hlength (c : Fin 2) : (∑ k ∈ Finset.range m, |X (k + 1) c - X k c|) ≤ 1 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact (Finset.sum_le_sum (fun j _ => hstep j c)).trans hw
  have hforward (i j : Fin (m + 1)) (hij : i ≤ j) (c : Fin 2) : |w j c - w i c| ≤ 1 := by
    have ht := Finset.sum_Ico_sub (f := fun k => X k c) (show i.val ≤ j.val from hij)
    rw [hX, hX] at ht
    rw [← ht]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => abs_nonneg _)).trans (hlength c)
    intro k hk
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le (Nat.le_of_lt_succ j.isLt))
  have hdiam (i j : Fin (m + 1)) (c : Fin 2) : |w j c - w i c| ≤ 1 := by
    rcases le_total i j with h | h
    · exact hforward i j h c
    · rw [abs_sub_comm]
      exact hforward j i h c
  have hmin (c : Fin 2) : ∃ i : Fin (m + 1), ∀ j, w i c ≤ w j c := by
    obtain ⟨i, _, hi⟩ := (Finset.univ : Finset (Fin (m + 1))).exists_min_image
      (fun j => w j c) ⟨0, Finset.mem_univ _⟩
    exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩
  choose i hi using hmin
  have hcoord (k : Fin (m + 1)) (c : Fin 2) :
      0 ≤ w k c - w (i c) c ∧ w k c - w (i c) c ≤ 1 :=
    ⟨sub_nonneg.mpr (hi c k), (le_abs_self _).trans (hdiam (i c) k c)⟩
  refine ⟨0, -w (i 0) 0, -w (i 1) 1, fun k => ?_⟩
  change (∀ c, 0 ≤ Specs.RigidPlacement 0 _ _ (w k) c) ∧
    (∀ c, Specs.RigidPlacement 0 _ _ (w k) c ≤ 1)
  have hp : ∀ c : Fin 2,
      Specs.RigidPlacement 0 (-w (i 0) 0) (-w (i 1) 1) (w k) c = w k c - w (i c) c := by
    intro c
    by_cases hc : c = 0
    · subst c
      simp [Specs.RigidPlacement, sub_eq_add_neg]
    · have hc' : c = 1 := by
        apply Fin.ext
        have h0 : c.val ≠ 0 := fun hz => hc (Fin.ext hz)
        have h2 := c.isLt
        change c.val = 1
        omega
      subst c
      simp [Specs.RigidPlacement, sub_eq_add_neg, show (1 : Fin 2) ≠ 0 by decide]
  exact ⟨fun c => (hp c).symm ▸ (hcoord k c).1, fun c => (hp c).symm ▸ (hcoord k c).2⟩

end MoserWormCoverDag.HalfRadiusSquareUniversalWormCoverWitness

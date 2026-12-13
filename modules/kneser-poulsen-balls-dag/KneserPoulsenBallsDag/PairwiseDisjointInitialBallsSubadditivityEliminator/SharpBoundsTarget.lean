import KneserPoulsenBallsDag.Specs
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace KneserPoulsenBallsDag.PairwiseDisjointInitialBallsSubadditivityEliminator

open MeasureTheory Metric Specs WithLp

private theorem dist_square {d : ℕ} (a b : Fin d → ℝ) :
    (dist (toLp 2 a) (toLp 2 b)) ^ 2 = ∑ j : Fin d, (a j - b j) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt]
  · simp [Real.dist_eq, sq_abs]
  · positivity

private theorem preimage_closedBall {d : ℕ} (c : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    toLp 2 ⁻¹' closedBall (toLp 2 c) r = ClosedBallSet c r := by
  ext x
  change dist (toLp 2 x) (toLp 2 c) ≤ r ↔ (∑ j : Fin d, (x j - c j) ^ 2) ≤ r ^ 2
  rw [← dist_square x c, sq_le_sq₀ dist_nonneg hr]

private theorem vol_union_eq {d n : ℕ} (c : Fin n → Fin d → ℝ) (r : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i) :
    volume (⋃ i, ClosedBallSet (c i) (r i)) = volume (⋃ i, closedBall (toLp 2 (c i)) (r i)) := by
  have hm : MeasurableSet (⋃ i, closedBall (toLp 2 (c i)) (r i)) :=
    MeasurableSet.iUnion fun _ => measurableSet_closedBall
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hm.nullMeasurableSet,
    Set.preimage_iUnion]
  simp_rw [preimage_closedBall (c _) (hr _)]

theorem disjoint_balls_subadd_kp_ok : PairwiseDisjointInitialBallsSubadditivityEliminatorSpec := by
  intro d n p q r hd _ hr hsep
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [vol_union_eq p r (fun i => (hr i).le), vol_union_eq q r (fun i => (hr i).le)]
  have hdisj : Pairwise (fun i j : Fin n =>
      Disjoint (ball (toLp 2 (p i)) (r i)) (ball (toLp 2 (p j)) (r j))) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hxi hxj => ?_
    have hi : dist x (toLp 2 (p i)) < r i := hxi
    have hj : dist x (toLp 2 (p j)) < r j := hxj
    have hb := dist_triangle_left (toLp 2 (p i)) (toLp 2 (p j)) x
    have hlt : dist (toLp 2 (p i)) (toLp 2 (p j)) < r i + r j := by linarith
    have hge := hsep i j hij
    rw [← dist_square] at hge
    exact (not_lt_of_ge ((sq_le_sq₀ (add_nonneg (hr i).le (hr j).le) dist_nonneg).mp hge)) hlt
  calc
    _ ≤ ∑' i, volume (closedBall (toLp 2 (q i)) (r i)) := measure_iUnion_le _
    _ = ∑' i, volume (ball (toLp 2 (p i)) (r i)) := by
      congr 1
      funext i
      simp only [Measure.addHaar_closedBall_eq_addHaar_ball volume,
        Measure.addHaar_ball_center volume]
    _ = volume (⋃ i, ball (toLp 2 (p i)) (r i)) :=
      (measure_iUnion hdisj (fun _ => measurableSet_ball)).symm
    _ ≤ _ := measure_mono (Set.iUnion_mono fun _ => ball_subset_closedBall)

#print axioms disjoint_balls_subadd_kp_ok

end KneserPoulsenBallsDag.PairwiseDisjointInitialBallsSubadditivityEliminator

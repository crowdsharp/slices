import KneserPoulsenBallsDag.Specs
import Mathlib.Tactic.Ring

namespace KneserPoulsenBallsDag.SingleBallN1TranslationEqualVolumeEliminator

open MeasureTheory Specs

theorem n1_single_ball_kp_ok : SingleBallN1TranslationEqualVolumeEliminatorSpec := by
  intro d p q r _ _
  have collapse (c : Fin 1 → Fin d → ℝ) : (⋃ i : Fin 1, ClosedBallSet (c i) (r i)) =
      ClosedBallSet (c 0) (r 0) := by
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun hx => ⟨0, hx⟩⟩
  rw [collapse p, collapse q]
  have hpre : (fun x : Fin d → ℝ => x + (p 0 - q 0)) ⁻¹' ClosedBallSet (p 0) (r 0) =
      ClosedBallSet (q 0) (r 0) := by
    ext x
    change (∑ a : Fin d, ((x a + (p 0 a - q 0 a) - p 0 a) ^ 2)) ≤ (r 0) ^ 2 ↔
      (∑ a : Fin d, ((x a - q 0 a) ^ 2)) ≤ (r 0) ^ 2
    have shift (a : Fin d) : x a + (p 0 a - q 0 a) - p 0 a = x a - q 0 a := by ring
    simp only [shift]
  rw [← hpre, measure_preimage_add_right]

#print axioms n1_single_ball_kp_ok

end KneserPoulsenBallsDag.SingleBallN1TranslationEqualVolumeEliminator

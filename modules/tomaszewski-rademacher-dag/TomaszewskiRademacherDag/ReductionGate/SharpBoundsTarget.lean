import TomaszewskiRademacherDag.Specs
namespace TomaszewskiRademacherDag.ReductionGate
open TomaszewskiRademacherDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro symmetry heavy light n a ha
  change 2 ^ n ≤ 2 * (Finset.univ.filter (fun ε : Fin n → Bool => |rademacherSum a ε| ≤ 1)).card
  rw [symmetry n a]
  have squares : (∑ i : Fin n, |a i| ^ 2) ≤ 1 := by simpa only [sq_abs] using ha
  by_cases h : ∃ k : Fin n, (1 / 2 : ℝ) ≤ |a k|
  · exact heavy n (fun i => |a i|) (fun i => abs_nonneg _) squares h
  · exact light n (fun i => |a i|) (fun i => ⟨abs_nonneg _, lt_of_not_ge (fun hi => h ⟨i, hi⟩)⟩) squares
#print axioms reduction_gate_ok
end TomaszewskiRademacherDag.ReductionGate

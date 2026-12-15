import TomaszewskiRademacherDag.Specs
namespace TomaszewskiRademacherDag.AntipodalSignSymmetryAdapter
open TomaszewskiRademacherDag.Specs
theorem antipodal_sign_symmetry_ok : AntipodalSignSymmetryAdapterSpec := by
  intro n a
  classical
  let flip := fun (ε : Fin n → Bool) i => if a i < 0 then !ε i else ε i
  have involution : Function.Involutive flip := by
    intro ε
    funext i
    by_cases h : a i < 0 <;> simp [flip, h]
  have hsum (ε : Fin n → Bool) :
      rademacherSum (fun i => |a i|) (flip ε) = rademacherSum a ε := by
    unfold rademacherSum
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : a i < 0
    · cases hb : ε i <;> simp [flip, h, hb, abs_of_neg h]
    · simp [flip, h, abs_of_nonneg (le_of_not_gt h)]
  exact Finset.card_bijective flip involution.bijective
    (fun ε => by simp [hsum])
#print axioms antipodal_sign_symmetry_ok
end TomaszewskiRademacherDag.AntipodalSignSymmetryAdapter

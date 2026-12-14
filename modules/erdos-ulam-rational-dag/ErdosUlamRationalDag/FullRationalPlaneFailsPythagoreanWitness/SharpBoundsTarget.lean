import ErdosUlamRationalDag.Specs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Linarith.Frontend

open scoped Classical

namespace ErdosUlamRationalDag.FullRationalPlaneFailsPythagoreanWitness


theorem q2_fails_pythagorean_sqrt2_ok : ErdosUlamRationalDag.Specs.FullRationalPlaneFailsPythagoreanWitnessSpec := by

  intro h
  obtain ⟨r, hr⟩ := h (fun _ => 0) ⟨0, 0, by simp, by simp⟩
    (fun _ => 1) ⟨1, 1, by simp, by simp⟩
  have hr2 : (r : ℝ) ^ 2 = 2 := by norm_num at hr; exact hr.symm
  have hs : (Real.sqrt 2) ^ 2 = (r : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num), hr2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hp | hn
  · exact irrational_sqrt_two ⟨r, hp.symm⟩
  · exact irrational_sqrt_two ⟨-r, by simpa using hn.symm⟩


end ErdosUlamRationalDag.FullRationalPlaneFailsPythagoreanWitness

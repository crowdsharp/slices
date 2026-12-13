import SquarefreeGapsDag.Specs
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace SquarefreeGapsDag.ConsecutiveNonSquarefreeRun4Witness


theorem non_sqfree_run4_242_ok : SquarefreeGapsDag.Specs.ConsecutiveNonSquarefreeRun4WitnessSpec := by
  intro m hm
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
  have block (m d : ℕ) (hd : 2 ≤ d) (h : d*d ∣ m) : ¬ Squarefree m := by
    intro hs
    have hu := hs d h
    have he := Nat.isUnit_iff.mp hu
    omega
  interval_cases m
  · exact block 242 11 (by decide) ⟨2, rfl⟩
  · exact block 243 3 (by decide) ⟨27, rfl⟩
  · exact block 244 2 (by decide) ⟨61, rfl⟩
  · exact block 245 7 (by decide) ⟨5, rfl⟩

end SquarefreeGapsDag.ConsecutiveNonSquarefreeRun4Witness

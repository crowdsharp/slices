import PollockTetrahedralDag.Specs
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace PollockTetrahedralDag.SeventeenRequiresFiveTetrahedralSharpnessWitness

open PollockTetrahedralDag.Specs

private theorem allowed (x : ℕ) (hx : tetNum x ≤ 17) :
    tetNum x = 0 ∨ tetNum x = 1 ∨ tetNum x = 4 ∨ tetNum x = 10 := by
  have hs : x ≤ 3 := by
    by_contra! hn
    have hm : 120 ≤ x * (x + 1) * (x + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (show 4 ≤ x by omega) (show 5 ≤ x + 1 by omega))
        (show 6 ≤ x + 2 by omega)
    unfold tetNum at hx
    omega
  interval_cases x <;> unfold tetNum <;> decide

theorem seventeen_needs_5_tet_ok : PollockTetrahedralDag.Specs.SeventeenRequiresFiveTetrahedralSharpnessWitnessSpec := by
  refine ⟨?_, ⟨3, 2, 1, 1, 1, rfl⟩⟩
  rintro ⟨a, b, c, d, h⟩
  have ha := allowed a (by omega)
  have hb := allowed b (by omega)
  have hc := allowed c (by omega)
  have hd := allowed d (by omega)
  omega

end PollockTetrahedralDag.SeventeenRequiresFiveTetrahedralSharpnessWitness

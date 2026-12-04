import TwinJacobsthal.TwinMaximum

namespace TwinJacobsthal

/-- Survivor predicate for the fixed even shift 2h. -/
def ShiftGood (m h : ℕ) (x : ℤ) : Prop := PairGood m x (x + 2 * h)

theorem shiftBound_iff_intervalBound (m h L : ℕ) :
    ShiftBound m h L ↔ IntervalBound (ShiftGood m h) L := by
  constructor
  · exact fun hb => hb.2
  · exact fun hb => ⟨hb.positive, hb⟩

/-- The actual least interval length for the fixed even shift 2h. -/
noncomputable def shiftJacobsthal (m h : ℕ) : ℕ := intervalLength (ShiftGood m h)

theorem shiftJacobsthal_exact {m : ℕ} (hm : Squarefree m) (h : ℕ) :
    IntervalExact (ShiftGood m h) (shiftJacobsthal m h) := by
  obtain ⟨L, hL⟩ := exists_pairedBound_of_squarefree hm
  exact intervalLength_exact ⟨L, (shiftBound_of_pairedBound h hL).2⟩

theorem shiftJacobsthal_bound {m : ℕ} (hm : Squarefree m) (h : ℕ) :
    ShiftBound m h (shiftJacobsthal m h) :=
  (shiftBound_iff_intervalBound _ _ _).mpr (shiftJacobsthal_exact hm h).1

/-- The fixed-shift inequality in Corollary 2.2(1), as an inequality of values. -/
theorem shiftJacobsthal_le_pairedJacobsthal {m : ℕ} (hm : Squarefree m) (h : ℕ) :
    shiftJacobsthal m h ≤ pairedJacobsthal m :=
  (shiftJacobsthal_exact hm h).2 _
    (shiftBound_of_pairedBound h (pairedJacobsthal_exact hm).1).2

theorem shiftJacobsthal_one (m : ℕ) : shiftJacobsthal m 1 = twinJacobsthal m := by
  unfold shiftJacobsthal twinJacobsthal ShiftGood TwinGood
  norm_num

theorem twinJacobsthal_le_pairedJacobsthal {m : ℕ} (hm : Squarefree m) :
    twinJacobsthal m ≤ pairedJacobsthal m := by
  rw [← shiftJacobsthal_one]
  exact shiftJacobsthal_le_pairedJacobsthal hm 1

end TwinJacobsthal

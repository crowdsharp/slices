import TwinJacobsthal.MillsCandidateTransfer

namespace TwinJacobsthal
noncomputable section

/-- All three shift classes choose a progression avoiding 2 and 3. -/
theorem mills_six_wheel_shift_classes :
    millsSixResidue 1 = 5 ∧ millsSixResidue 2 = 1 ∧ millsSixResidue 3 = 1 := by
  decide +kernel

/-- Two complete blocks in the open paired window (100,120). -/
theorem mills_six_integral_window :
    millsIntervalFirst 2 10 = 101 ∧ millsPairLength 2 1 10 = 17 ∧
      millsSixLength 2 1 10 = 2 := by
  norm_num [millsSixLength, millsPairLength, millsIntervalFirst, millsIntervalStop,
    Real.rpow_two]

theorem mills_six_integral_points :
    millsSixPoint 101 1 0 = 101 ∧ millsSixPoint 101 1 1 = 107 := by
  decide +kernel

/-- Short windows need not contain a complete six-block. -/
theorem mills_six_short_window : millsSixLength 2 1 3 = 0 := by
  norm_num [millsSixLength, millsPairLength, millsIntervalFirst, millsIntervalStop,
    Real.rpow_two]

/-- At prime 5, the classes are distinct for shift 2 and coincide for shift 10. -/
theorem mills_six_collision_classes :
    millsSixBadResidues 101 1 5 = {2, 4} ∧ millsSixBadResidues 101 5 5 = {2} := by
  decide +kernel

end
end TwinJacobsthal

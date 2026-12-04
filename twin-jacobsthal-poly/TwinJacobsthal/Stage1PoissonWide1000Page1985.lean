import TwinJacobsthal.Stage1PoissonWide1000Data

namespace TwinJacobsthal.Stage1.PoissonWide1000

set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem steps_1985 :
    (List.range' 1985 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1993 :
    (List.range' 1993 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_2001 :
    (List.range' 2001 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_2009 :
    (List.range' 2009 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_2017 :
    (List.range' 2017 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_2025 :
    (List.range' 2025 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_2033 :
    (List.range' 2033 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_2041 :
    (List.range' 2041 8).all (fun j => decide (step j)) = true := by
  decide +kernel

theorem check_1985 (j : ℕ) (hL : 1985 ≤ j) (hR : j < 2049) :
    step j := by
  by_cases h1985 : j < 1993
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1985) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1993 : j < 2001
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1993) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h2001 : j < 2009
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_2001) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h2009 : j < 2017
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_2009) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h2017 : j < 2025
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_2017) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h2025 : j < 2033
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_2025) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h2033 : j < 2041
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_2033) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  exact of_decide_eq_true ((List.all_eq_true.mp steps_2041) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))

end TwinJacobsthal.Stage1.PoissonWide1000

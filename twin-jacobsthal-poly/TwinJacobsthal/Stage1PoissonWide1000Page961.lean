import TwinJacobsthal.Stage1PoissonWide1000Data

namespace TwinJacobsthal.Stage1.PoissonWide1000

set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem steps_961 :
    (List.range' 961 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_969 :
    (List.range' 969 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_977 :
    (List.range' 977 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_985 :
    (List.range' 985 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_993 :
    (List.range' 993 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1001 :
    (List.range' 1001 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1009 :
    (List.range' 1009 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1017 :
    (List.range' 1017 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1025 :
    (List.range' 1025 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1033 :
    (List.range' 1033 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1041 :
    (List.range' 1041 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1049 :
    (List.range' 1049 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1057 :
    (List.range' 1057 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1065 :
    (List.range' 1065 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1073 :
    (List.range' 1073 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1081 :
    (List.range' 1081 8).all (fun j => decide (step j)) = true := by
  decide +kernel

theorem check_961 (j : ℕ) (hL : 961 ≤ j) (hR : j < 1089) :
    step j := by
  by_cases h961 : j < 969
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_961) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h969 : j < 977
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_969) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h977 : j < 985
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_977) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h985 : j < 993
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_985) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h993 : j < 1001
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_993) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1001 : j < 1009
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1001) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1009 : j < 1017
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1009) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1017 : j < 1025
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1017) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1025 : j < 1033
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1025) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1033 : j < 1041
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1033) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1041 : j < 1049
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1041) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1049 : j < 1057
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1049) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1057 : j < 1065
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1057) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1065 : j < 1073
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1065) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1073 : j < 1081
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1073) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  exact of_decide_eq_true ((List.all_eq_true.mp steps_1081) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))

end TwinJacobsthal.Stage1.PoissonWide1000

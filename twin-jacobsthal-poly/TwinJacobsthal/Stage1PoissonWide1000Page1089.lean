import TwinJacobsthal.Stage1PoissonWide1000Data

namespace TwinJacobsthal.Stage1.PoissonWide1000

set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem steps_1089 :
    (List.range' 1089 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1097 :
    (List.range' 1097 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1105 :
    (List.range' 1105 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1113 :
    (List.range' 1113 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1121 :
    (List.range' 1121 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1129 :
    (List.range' 1129 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1137 :
    (List.range' 1137 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1145 :
    (List.range' 1145 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1153 :
    (List.range' 1153 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1161 :
    (List.range' 1161 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1169 :
    (List.range' 1169 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1177 :
    (List.range' 1177 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1185 :
    (List.range' 1185 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1193 :
    (List.range' 1193 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1201 :
    (List.range' 1201 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1209 :
    (List.range' 1209 8).all (fun j => decide (step j)) = true := by
  decide +kernel

theorem check_1089 (j : ℕ) (hL : 1089 ≤ j) (hR : j < 1217) :
    step j := by
  by_cases h1089 : j < 1097
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1089) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1097 : j < 1105
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1097) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1105 : j < 1113
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1105) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1113 : j < 1121
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1113) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1121 : j < 1129
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1121) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1129 : j < 1137
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1129) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1137 : j < 1145
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1137) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1145 : j < 1153
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1145) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1153 : j < 1161
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1153) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1161 : j < 1169
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1161) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1169 : j < 1177
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1169) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1177 : j < 1185
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1177) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1185 : j < 1193
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1185) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1193 : j < 1201
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1193) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1201 : j < 1209
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1201) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  exact of_decide_eq_true ((List.all_eq_true.mp steps_1209) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))

end TwinJacobsthal.Stage1.PoissonWide1000

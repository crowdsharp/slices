import TwinJacobsthal.Stage1PoissonWide1000Data

namespace TwinJacobsthal.Stage1.PoissonWide1000

set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem steps_1217 :
    (List.range' 1217 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1225 :
    (List.range' 1225 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1233 :
    (List.range' 1233 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1241 :
    (List.range' 1241 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1249 :
    (List.range' 1249 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1257 :
    (List.range' 1257 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1265 :
    (List.range' 1265 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1273 :
    (List.range' 1273 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1281 :
    (List.range' 1281 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1289 :
    (List.range' 1289 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1297 :
    (List.range' 1297 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1305 :
    (List.range' 1305 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1313 :
    (List.range' 1313 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1321 :
    (List.range' 1321 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1329 :
    (List.range' 1329 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1337 :
    (List.range' 1337 8).all (fun j => decide (step j)) = true := by
  decide +kernel

theorem check_1217 (j : ℕ) (hL : 1217 ≤ j) (hR : j < 1345) :
    step j := by
  by_cases h1217 : j < 1225
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1217) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1225 : j < 1233
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1225) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1233 : j < 1241
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1233) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1241 : j < 1249
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1241) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1249 : j < 1257
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1249) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1257 : j < 1265
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1257) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1265 : j < 1273
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1265) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1273 : j < 1281
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1273) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1281 : j < 1289
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1281) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1289 : j < 1297
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1289) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1297 : j < 1305
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1297) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1305 : j < 1313
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1305) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1313 : j < 1321
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1313) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1321 : j < 1329
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1321) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1329 : j < 1337
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1329) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  exact of_decide_eq_true ((List.all_eq_true.mp steps_1337) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))

end TwinJacobsthal.Stage1.PoissonWide1000

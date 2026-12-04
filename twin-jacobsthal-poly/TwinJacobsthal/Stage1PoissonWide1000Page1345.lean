import TwinJacobsthal.Stage1PoissonWide1000Data

namespace TwinJacobsthal.Stage1.PoissonWide1000

set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem steps_1345 :
    (List.range' 1345 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1353 :
    (List.range' 1353 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1361 :
    (List.range' 1361 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1369 :
    (List.range' 1369 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1377 :
    (List.range' 1377 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1385 :
    (List.range' 1385 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1393 :
    (List.range' 1393 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1401 :
    (List.range' 1401 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1409 :
    (List.range' 1409 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1417 :
    (List.range' 1417 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1425 :
    (List.range' 1425 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1433 :
    (List.range' 1433 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1441 :
    (List.range' 1441 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1449 :
    (List.range' 1449 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1457 :
    (List.range' 1457 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1465 :
    (List.range' 1465 8).all (fun j => decide (step j)) = true := by
  decide +kernel

theorem check_1345 (j : ℕ) (hL : 1345 ≤ j) (hR : j < 1473) :
    step j := by
  by_cases h1345 : j < 1353
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1345) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1353 : j < 1361
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1353) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1361 : j < 1369
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1361) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1369 : j < 1377
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1369) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1377 : j < 1385
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1377) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1385 : j < 1393
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1385) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1393 : j < 1401
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1393) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1401 : j < 1409
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1401) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1409 : j < 1417
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1409) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1417 : j < 1425
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1417) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1425 : j < 1433
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1425) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1433 : j < 1441
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1433) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1441 : j < 1449
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1441) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1449 : j < 1457
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1449) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1457 : j < 1465
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1457) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  exact of_decide_eq_true ((List.all_eq_true.mp steps_1465) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))

end TwinJacobsthal.Stage1.PoissonWide1000

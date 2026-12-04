import TwinJacobsthal.Stage1PoissonWide1000Data

namespace TwinJacobsthal.Stage1.PoissonWide1000

set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem steps_1473 :
    (List.range' 1473 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1481 :
    (List.range' 1481 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1489 :
    (List.range' 1489 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1497 :
    (List.range' 1497 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1505 :
    (List.range' 1505 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1513 :
    (List.range' 1513 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1521 :
    (List.range' 1521 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1529 :
    (List.range' 1529 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1537 :
    (List.range' 1537 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1545 :
    (List.range' 1545 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1553 :
    (List.range' 1553 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1561 :
    (List.range' 1561 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1569 :
    (List.range' 1569 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1577 :
    (List.range' 1577 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1585 :
    (List.range' 1585 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1593 :
    (List.range' 1593 8).all (fun j => decide (step j)) = true := by
  decide +kernel

theorem check_1473 (j : ℕ) (hL : 1473 ≤ j) (hR : j < 1601) :
    step j := by
  by_cases h1473 : j < 1481
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1473) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1481 : j < 1489
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1481) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1489 : j < 1497
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1489) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1497 : j < 1505
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1497) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1505 : j < 1513
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1505) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1513 : j < 1521
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1513) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1521 : j < 1529
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1521) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1529 : j < 1537
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1529) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1537 : j < 1545
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1537) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1545 : j < 1553
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1545) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1553 : j < 1561
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1553) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1561 : j < 1569
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1561) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1569 : j < 1577
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1569) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1577 : j < 1585
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1577) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1585 : j < 1593
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1585) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  exact of_decide_eq_true ((List.all_eq_true.mp steps_1593) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))

end TwinJacobsthal.Stage1.PoissonWide1000

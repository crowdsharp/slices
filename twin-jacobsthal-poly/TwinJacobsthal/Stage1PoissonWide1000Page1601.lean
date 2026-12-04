import TwinJacobsthal.Stage1PoissonWide1000Data

namespace TwinJacobsthal.Stage1.PoissonWide1000

set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem steps_1601 :
    (List.range' 1601 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1609 :
    (List.range' 1609 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1617 :
    (List.range' 1617 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1625 :
    (List.range' 1625 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1633 :
    (List.range' 1633 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1641 :
    (List.range' 1641 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1649 :
    (List.range' 1649 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1657 :
    (List.range' 1657 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1665 :
    (List.range' 1665 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1673 :
    (List.range' 1673 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1681 :
    (List.range' 1681 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1689 :
    (List.range' 1689 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1697 :
    (List.range' 1697 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1705 :
    (List.range' 1705 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1713 :
    (List.range' 1713 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1721 :
    (List.range' 1721 8).all (fun j => decide (step j)) = true := by
  decide +kernel

theorem check_1601 (j : ℕ) (hL : 1601 ≤ j) (hR : j < 1729) :
    step j := by
  by_cases h1601 : j < 1609
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1601) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1609 : j < 1617
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1609) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1617 : j < 1625
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1617) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1625 : j < 1633
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1625) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1633 : j < 1641
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1633) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1641 : j < 1649
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1641) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1649 : j < 1657
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1649) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1657 : j < 1665
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1657) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1665 : j < 1673
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1665) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1673 : j < 1681
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1673) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1681 : j < 1689
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1681) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1689 : j < 1697
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1689) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1697 : j < 1705
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1697) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1705 : j < 1713
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1705) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1713 : j < 1721
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1713) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  exact of_decide_eq_true ((List.all_eq_true.mp steps_1721) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))

end TwinJacobsthal.Stage1.PoissonWide1000

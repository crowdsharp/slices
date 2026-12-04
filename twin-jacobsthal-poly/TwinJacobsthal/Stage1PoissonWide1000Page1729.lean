import TwinJacobsthal.Stage1PoissonWide1000Data

namespace TwinJacobsthal.Stage1.PoissonWide1000

set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem steps_1729 :
    (List.range' 1729 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1737 :
    (List.range' 1737 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1745 :
    (List.range' 1745 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1753 :
    (List.range' 1753 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1761 :
    (List.range' 1761 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1769 :
    (List.range' 1769 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1777 :
    (List.range' 1777 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1785 :
    (List.range' 1785 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1793 :
    (List.range' 1793 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1801 :
    (List.range' 1801 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1809 :
    (List.range' 1809 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1817 :
    (List.range' 1817 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1825 :
    (List.range' 1825 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1833 :
    (List.range' 1833 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1841 :
    (List.range' 1841 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1849 :
    (List.range' 1849 8).all (fun j => decide (step j)) = true := by
  decide +kernel

theorem check_1729 (j : ℕ) (hL : 1729 ≤ j) (hR : j < 1857) :
    step j := by
  by_cases h1729 : j < 1737
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1729) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1737 : j < 1745
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1737) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1745 : j < 1753
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1745) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1753 : j < 1761
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1753) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1761 : j < 1769
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1761) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1769 : j < 1777
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1769) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1777 : j < 1785
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1777) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1785 : j < 1793
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1785) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1793 : j < 1801
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1793) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1801 : j < 1809
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1801) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1809 : j < 1817
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1809) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1817 : j < 1825
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1817) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1825 : j < 1833
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1825) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1833 : j < 1841
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1833) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1841 : j < 1849
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1841) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  exact of_decide_eq_true ((List.all_eq_true.mp steps_1849) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))

end TwinJacobsthal.Stage1.PoissonWide1000

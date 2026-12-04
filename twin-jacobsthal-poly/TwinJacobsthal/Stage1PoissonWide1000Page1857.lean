import TwinJacobsthal.Stage1PoissonWide1000Data

namespace TwinJacobsthal.Stage1.PoissonWide1000

set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem steps_1857 :
    (List.range' 1857 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1865 :
    (List.range' 1865 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1873 :
    (List.range' 1873 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1881 :
    (List.range' 1881 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1889 :
    (List.range' 1889 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1897 :
    (List.range' 1897 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1905 :
    (List.range' 1905 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1913 :
    (List.range' 1913 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1921 :
    (List.range' 1921 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1929 :
    (List.range' 1929 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1937 :
    (List.range' 1937 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1945 :
    (List.range' 1945 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1953 :
    (List.range' 1953 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1961 :
    (List.range' 1961 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1969 :
    (List.range' 1969 8).all (fun j => decide (step j)) = true := by
  decide +kernel

private theorem steps_1977 :
    (List.range' 1977 8).all (fun j => decide (step j)) = true := by
  decide +kernel

theorem check_1857 (j : ℕ) (hL : 1857 ≤ j) (hR : j < 1985) :
    step j := by
  by_cases h1857 : j < 1865
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1857) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1865 : j < 1873
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1865) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1873 : j < 1881
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1873) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1881 : j < 1889
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1881) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1889 : j < 1897
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1889) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1897 : j < 1905
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1897) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1905 : j < 1913
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1905) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1913 : j < 1921
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1913) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1921 : j < 1929
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1921) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1929 : j < 1937
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1929) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1937 : j < 1945
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1937) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1945 : j < 1953
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1945) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1953 : j < 1961
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1953) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1961 : j < 1969
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1961) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  by_cases h1969 : j < 1977
  · exact of_decide_eq_true ((List.all_eq_true.mp steps_1969) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  exact of_decide_eq_true ((List.all_eq_true.mp steps_1977) j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩))

end TwinJacobsthal.Stage1.PoissonWide1000

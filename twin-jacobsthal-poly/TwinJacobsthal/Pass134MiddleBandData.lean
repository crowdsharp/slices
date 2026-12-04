import TwinJacobsthal.Pass134UpperBandData

namespace TwinJacobsthal.Pass134
open Pass102.DPMesh
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def middleBlock (j : ℕ) : ℕ := 23855 + 64*((j-23855)/64)

def quarterBits (j : ℕ) : ℕ := (125*middleBlock j-1387024)/15268

def middleExcess (j : ℕ) : ℕ :=
  let n := quarterBits j
  let a := D*1000^n
  let b := 1189^n-1000^n
  (a+b-1)/b

private theorem middle_upper_band_check :
    (List.range 5841).all (fun k => decide
      (D+middleExcess (23855+k) ≤ upper (23855+k))) = true := by decide +kernel

theorem middle_upper_band_entry {j : ℕ} (hj : 23855 ≤ j) (hju : j < 29696) :
    D+middleExcess j ≤ upper j := by
  have h := List.all_eq_true.mp middle_upper_band_check (j-23855) (List.mem_range.mpr (by omega))
  have he : 23855+(j-23855)=j := by omega
  simpa only [he,decide_eq_true_eq] using h

end TwinJacobsthal.Pass134

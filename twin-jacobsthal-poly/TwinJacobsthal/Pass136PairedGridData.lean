import TwinJacobsthal.Pass134UpperAnchor

namespace TwinJacobsthal.Pass136
open Pass102.DPMesh
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def pairedExpQ (j : ℕ) : ℚ := (j:ℚ)/2048-1/10^6

def pairedLogQ (x : ℚ) : ℚ :=
  6931481808/10^10 - ∑ k ∈ Finset.range 10, (1-x/2)^(k+1)/(k+1:ℕ)

def pairedShapeQ (j : ℕ) : ℚ :=
  let x := pairedExpQ j
  4*x^2-2*x^2*pairedLogQ x-4*x+1

def pairedErrorQ (j : ℕ) : ℚ :=
  let x := pairedExpQ j
  (83*x^2+7+(x-1)^2)/10^6

def pairWindowQ (x : ℚ) : ℚ :=
  (80/91)*(x/2-1)^2-(6/10^6)*(x/2-1)

def pairedJFloorQ (j : ℕ) : ℚ := (15768337/10^8)*pairedShapeQ j-pairedErrorQ j+(315/1000)*(pairWindowQ (pairedExpQ j))^2-3/10^6

private def denom : ℤ := 32000000

private def numer (j : ℕ) : ℤ := 15625*j-32

private def logDenom : ℤ := 10^10*2520*(2*denom)^10

private def logNumer (a : ℤ) : ℤ :=
  6931481808*2520*(2*denom)^10 - 10^10 * ∑ k ∈ Finset.range 10,
    ((2520/(k+1):ℕ):ℤ)*(2*denom-a)^(k+1)*(2*denom)^(9-k)

private def shapeDenom : ℤ := denom^2*logDenom

private def shapeNumer (a : ℤ) : ℤ :=
  (4*a^2-4*a*denom+denom^2)*logDenom-2*a^2*logNumer a

private def errorDenom : ℤ := 10^6*denom^2

private def errorNumer (a : ℤ) : ℤ :=
  83*a^2+7*denom^2+(a-denom)^2

private def windowDenom : ℤ := 91*10^6*(2*denom)^2

private def windowNumer (a : ℤ) : ℤ :=
  80*10^6*(a-2*denom)^2-6*91*(a-2*denom)*(2*denom)

private def gainDenom : ℤ := 1000*10^6*windowDenom^2

private def gainNumer (a : ℤ) : ℤ :=
  315*10^6*(windowNumer a)^2-3*1000*windowDenom^2

private def floorDenom : ℤ := 10^8*shapeDenom*errorDenom*gainDenom

private def floorNumer (a : ℤ) : ℤ :=
  (15768337*shapeNumer a*errorDenom-10^8*shapeDenom*errorNumer a)*gainDenom +
    gainNumer a*(10^8*shapeDenom*errorDenom)

private theorem pairedExp_fraction (j : ℕ) : pairedExpQ j = (numer j:ℚ)/(denom:ℚ) := by
  unfold pairedExpQ numer denom
  push_cast
  ring

private theorem log_fraction (a : ℤ) : pairedLogQ ((a:ℚ)/(denom:ℚ)) = (logNumer a:ℚ)/(logDenom:ℚ) := by
  unfold pairedLogQ logNumer logDenom denom
  push_cast
  norm_num [Finset.sum_range_succ]
  ring

private theorem shape_fraction (j : ℕ) : pairedShapeQ j = (shapeNumer (numer j):ℚ)/(shapeDenom:ℚ) := by
  unfold pairedShapeQ
  dsimp only
  rw [pairedExp_fraction,log_fraction]
  unfold shapeNumer shapeDenom
  push_cast
  norm_num [denom,logDenom]
  ring

private theorem error_fraction (j : ℕ) : pairedErrorQ j = (errorNumer (numer j):ℚ)/(errorDenom:ℚ) := by
  unfold pairedErrorQ
  rw [pairedExp_fraction]
  unfold errorNumer errorDenom denom
  push_cast
  ring

private theorem window_fraction (j : ℕ) : pairWindowQ (pairedExpQ j) =
    (windowNumer (numer j):ℚ)/(windowDenom:ℚ) := by
  unfold pairWindowQ
  rw [pairedExp_fraction]
  unfold windowNumer windowDenom denom
  push_cast
  ring

private theorem floor_fraction (j : ℕ) : pairedJFloorQ j = (floorNumer (numer j):ℚ)/(floorDenom:ℚ) := by
  unfold pairedJFloorQ
  rw [shape_fraction,error_fraction,window_fraction]
  unfold floorNumer floorDenom gainNumer
  push_cast
  norm_num [shapeDenom,errorDenom,logDenom,denom,gainDenom,windowDenom]
  ring

private theorem paired_rows_checked : (List.range 226).all (fun k =>
    let j := 4997+k
    decide (0 ≤ shapeNumer (numer j) ∧ 0 < floorNumer (numer j) ∧
      (D:ℤ)*floorDenom ≤ (upper j:ℤ)*floorNumer (numer j))) = true := by
  decide +kernel

theorem paired_row_data {j : ℕ} (hj : 4997 ≤ j) (hjt : j ≤ 5222) :
    0 ≤ pairedShapeQ j ∧ 0 < pairedJFloorQ j ∧ (D:ℚ) ≤ (upper j:ℚ)*pairedJFloorQ j := by
  have h := List.all_eq_true.mp paired_rows_checked (j-4997) (List.mem_range.mpr (by omega))
  have he : 4997+(j-4997)=j := by omega
  have hh : 0 ≤ shapeNumer (numer j) ∧ 0 < floorNumer (numer j) ∧
      (D:ℤ)*floorDenom ≤ (upper j:ℤ)*floorNumer (numer j) := by
    simpa only [he,decide_eq_true_eq] using h
  have hs : 0 ≤ (shapeDenom:ℚ) := by norm_num [shapeDenom,logDenom,denom]
  have hf : 0 < (floorDenom:ℚ) := by norm_num [floorDenom,shapeDenom,errorDenom,logDenom,denom,gainDenom,windowDenom]
  rw [shape_fraction,floor_fraction]
  refine ⟨div_nonneg (by exact_mod_cast hh.1) hs, div_pos (by exact_mod_cast hh.2.1) hf,?_⟩
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hf).mpr (by exact_mod_cast hh.2.2)

end TwinJacobsthal.Pass136

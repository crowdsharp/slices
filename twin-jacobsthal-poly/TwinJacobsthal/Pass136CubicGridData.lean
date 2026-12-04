import TwinJacobsthal.Pass134UpperAnchor

namespace TwinJacobsthal.Pass136
open Pass102.DPMesh
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def cubicExpQ (j : ℕ) : ℚ := (j:ℚ)/2048-1/10^6

def cubicLogQ (x : ℚ) : ℚ :=
  6931491808/10^10 - ∑ k ∈ Finset.range 8, (1-x/2)^(k+1)/(k+1:ℕ)

def cubicShapeQ (j : ℕ) : ℚ :=
  let x := cubicExpQ j
  4*x^2-2*x^2*cubicLogQ x-4*x+1

def cubicErrorQ (j : ℕ) : ℚ :=
  let x := cubicExpQ j
  (83*x^2+7+(x-1)^2)/10^6

def cubicJFloorQ (j : ℕ) : ℚ := (15768337/10^8)*cubicShapeQ j-cubicErrorQ j

private def denom : ℤ := 32000000

private def numer (j : ℕ) : ℤ := 15625*j-32

private def logDenom : ℤ := 10^10*840*(2*denom)^8

private def logNumer (a : ℤ) : ℤ :=
  6931491808*840*(2*denom)^8 - 10^10 * ∑ k ∈ Finset.range 8,
    ((840/(k+1):ℕ):ℤ)*(2*denom-a)^(k+1)*(2*denom)^(7-k)

private def shapeDenom : ℤ := denom^2*logDenom

private def shapeNumer (a : ℤ) : ℤ :=
  (4*a^2-4*a*denom+denom^2)*logDenom-2*a^2*logNumer a

private def errorDenom : ℤ := 10^6*denom^2

private def errorNumer (a : ℤ) : ℤ :=
  83*a^2+7*denom^2+(a-denom)^2

private def floorDenom : ℤ := 10^8*shapeDenom*errorDenom

private def floorNumer (a : ℤ) : ℤ :=
  15768337*shapeNumer a*errorDenom-10^8*shapeDenom*errorNumer a

private theorem cubicExp_fraction (j : ℕ) : cubicExpQ j = (numer j:ℚ)/(denom:ℚ) := by
  unfold cubicExpQ numer denom
  push_cast
  ring

private theorem log_fraction (a : ℤ) : cubicLogQ ((a:ℚ)/(denom:ℚ)) = (logNumer a:ℚ)/(logDenom:ℚ) := by
  unfold cubicLogQ logNumer logDenom denom
  push_cast
  norm_num [Finset.sum_range_succ]
  ring

private theorem shape_fraction (j : ℕ) : cubicShapeQ j = (shapeNumer (numer j):ℚ)/(shapeDenom:ℚ) := by
  unfold cubicShapeQ
  dsimp only
  rw [cubicExp_fraction,log_fraction]
  unfold shapeNumer shapeDenom
  push_cast
  norm_num [denom,logDenom]
  ring

private theorem error_fraction (j : ℕ) : cubicErrorQ j = (errorNumer (numer j):ℚ)/(errorDenom:ℚ) := by
  unfold cubicErrorQ
  rw [cubicExp_fraction]
  unfold errorNumer errorDenom denom
  push_cast
  ring

private theorem floor_fraction (j : ℕ) : cubicJFloorQ j = (floorNumer (numer j):ℚ)/(floorDenom:ℚ) := by
  unfold cubicJFloorQ
  rw [shape_fraction,error_fraction]
  unfold floorNumer floorDenom
  push_cast
  norm_num [shapeDenom,errorDenom,logDenom,denom]
  ring

private theorem cubic_rows_checked : (List.range 900).all (fun k =>
    let j := 4097+k
    decide (0 ≤ shapeNumer (numer j) ∧ 0 < floorNumer (numer j) ∧
      (D:ℤ)*floorDenom ≤ (upper j:ℤ)*floorNumer (numer j))) = true := by
  decide +kernel

theorem cubic_row_data {j : ℕ} (hj : 4097 ≤ j) (hjt : j ≤ 4996) :
    0 ≤ cubicShapeQ j ∧ 0 < cubicJFloorQ j ∧ (D:ℚ) ≤ (upper j:ℚ)*cubicJFloorQ j := by
  have h := List.all_eq_true.mp cubic_rows_checked (j-4097) (List.mem_range.mpr (by omega))
  have he : 4097+(j-4097)=j := by omega
  have hh : 0 ≤ shapeNumer (numer j) ∧ 0 < floorNumer (numer j) ∧
      (D:ℤ)*floorDenom ≤ (upper j:ℤ)*floorNumer (numer j) := by
    simpa only [he,decide_eq_true_eq] using h
  have hs : 0 ≤ (shapeDenom:ℚ) := by norm_num [shapeDenom,logDenom,denom]
  have hf : 0 < (floorDenom:ℚ) := by norm_num [floorDenom,shapeDenom,errorDenom,logDenom,denom]
  rw [shape_fraction,floor_fraction]
  refine ⟨div_nonneg (by exact_mod_cast hh.1) hs, div_pos (by exact_mod_cast hh.2.1) hf,?_⟩
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hf).mpr (by exact_mod_cast hh.2.2)

end TwinJacobsthal.Pass136

import TwinJacobsthal.Pass137Triangle
import TwinJacobsthal.Pass136PairedGrid

namespace TwinJacobsthal.Pass137
open Pass136 Pass102.DPMesh
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

def triangleLogQ (x : ℚ) : ℚ :=
  6931491808/10^10 - ∑ k ∈ Finset.range 12, (1-x/2)^(k+1)/(k+1:ℕ)

def triangleShapeQ (j : ℕ) : ℚ :=
  let x := pairedExpQ j
  4*x^2-2*x^2*triangleLogQ x-4*x+1

def triangleErrorQ (j : ℕ) : ℚ :=
  let x := pairedExpQ j
  (83*x^2+4+(x-1)^2+6*triangleLogQ x+18/10^6)/10^6

private def denom : ℤ := 32000000

private def numer (j : ℕ) : ℤ := 15625*j-32

private def logDenom : ℤ := 10^10*27720*(2*denom)^12

private def logNumer (a : ℤ) : ℤ :=
  6931491808*27720*(2*denom)^12 - 10^10 * ∑ k ∈ Finset.range 12,
    ((27720/(k+1):ℕ):ℤ)*(2*denom-a)^(k+1)*(2*denom)^(11-k)

private def shapeDenom : ℤ := denom^2*logDenom

private def shapeNumer (a : ℤ) : ℤ :=
  (4*a^2-4*a*denom+denom^2)*logDenom-2*a^2*logNumer a

private def errorDenom : ℤ := 10^12*denom^2*logDenom

private def errorNumer (a : ℤ) : ℤ :=
  (83*a^2+4*denom^2+(a-denom)^2)*10^6*logDenom +
    6*10^6*denom^2*logNumer a + 18*denom^2*logDenom


private def pairIndex : ℕ × ℕ → ℕ := fun (i,j) => i+j
private def cells : Finset (ℕ × ℕ) := (Finset.range 32) ×ˢ (Finset.range 32)

private def convData : List ℕ := [
  3671632836, 7127187468, 10382204161, 13450889944, 16346157542, 19079662676,
  21662324547, 24103982236, 26413667118, 28599866908, 30670175855, 32631803594,
  34491341638, 36254900438, 37928121138, 39516187004, 41024076876, 42456326414,
  43817038921, 45110259366, 46339610235, 47508665464, 48620464992, 49678134504,
  50684396042, 51641941662, 52553311206, 53420773878, 54246455735, 55032584582,
  55781000594, 56493529896, 53444482938, 50529069288, 47739198532, 45067406482,
  42506843929, 40051265772, 37694774429, 35431997900, 33257957685, 31167938822,
  29157669601, 27223068000, 25360361187, 23566018708, 21836748284, 20169491722,
  18561297931, 17009443962, 15511431220, 14064797226, 12667299388, 11316726884,
  10011146061, 8748588480, 7527297376, 6345539772, 5201667544, 4094177552,
  3021647852, 1982613384, 975812644
]

private def conv (s : ℕ) : ℕ := convData[s]?.getD 0

private theorem conv_checked :
    ∀ s : Fin 63, conv s = ∑ p ∈ cells.filter (fun p => pairIndex p = s),
      massNumerator p.1 * massNumerator p.2 := by
  decide +kernel

private def pairNumer (a : ℤ) : ℤ :=
  ∑ s ∈ Finset.range 63, (conv s:ℤ)*(max 0 (a-(66+(s:ℤ))*1000000))^2

private def pairDenom : ℤ := 2500*10^12*denom^2

private def floorDenom : ℤ := 10^8*shapeDenom*errorDenom*pairDenom

private def floorNumer (a : ℤ) : ℤ :=
  (15768337*shapeNumer a*errorDenom-10^8*shapeDenom*errorNumer a)*pairDenom +
    (197*pairNumer a)*(10^8*shapeDenom*errorDenom)

private theorem pairedExp_fraction (j : ℕ) : pairedExpQ j = (numer j:ℚ)/(denom:ℚ) := by
  unfold pairedExpQ numer denom
  push_cast
  ring

private theorem log_fraction (a : ℤ) : triangleLogQ ((a:ℚ)/(denom:ℚ)) = (logNumer a:ℚ)/(logDenom:ℚ) := by
  unfold triangleLogQ logNumer logDenom denom
  push_cast
  norm_num [Finset.sum_range_succ]
  ring

private theorem shape_fraction (j : ℕ) : triangleShapeQ j = (shapeNumer (numer j):ℚ)/(shapeDenom:ℚ) := by
  unfold triangleShapeQ
  dsimp only
  rw [pairedExp_fraction,log_fraction]
  unfold shapeNumer shapeDenom
  push_cast
  norm_num [denom,logDenom]
  ring

private theorem error_fraction (j : ℕ) : triangleErrorQ j = (errorNumer (numer j):ℚ)/(errorDenom:ℚ) := by
  unfold triangleErrorQ
  dsimp only
  rw [pairedExp_fraction]
  rw [log_fraction]
  unfold errorNumer errorDenom
  push_cast
  norm_num [denom,logDenom]
  ring


def triangleGainQ (j : ℕ) : ℚ := (197*(pairNumer (numer j):ℚ))/(pairDenom:ℚ)

def triangleJFloorQ (j : ℕ) : ℚ :=
  (15768337/10^8)*triangleShapeQ j-triangleErrorQ j+triangleGainQ j

theorem triangle_gain_cast (j : ℕ) :
    (triangleGainQ j:ℝ) = triangleFloor (pairedExpQ j:ℝ) + 3/10^6 := by
  unfold triangleFloor triangleGainQ
  rw [sub_add_cancel]
  let g : ℕ → ℝ := fun s => (max 0 ((numer j:ℝ)-(66+(s:ℝ))*1000000))^2
  have hres : ∀ i k, residual (pairedExpQ j:ℝ) i k ^ 2 = g (i+k)/(denom:ℝ)^2 := by
    intro i k
    rw [residual,pairedExp_fraction]
    push_cast
    rw [show (numer j:ℝ)/(denom:ℝ)-edge (i+1)-edge (k+1) =
        ((numer j:ℝ)-(66+((i+k:ℕ):ℝ))*1000000)/(denom:ℝ) by
      unfold edge
      push_cast
      norm_num [denom]
      ring]
    rw [← zero_div (denom:ℝ),max_div_div_right (by norm_num [denom]),div_pow]
  have hfiber : (∑ p ∈ cells, g (pairIndex p) * ((massNumerator p.1:ℝ)*(massNumerator p.2:ℝ))) =
      ∑ s ∈ Finset.range 63, (conv s:ℝ)*g s := by
    have hs : ∀ p ∈ cells, pairIndex p ∈ Finset.range 63 := by
      rintro ⟨i,k⟩ h
      have hi := Finset.mem_range.mp (Finset.mem_product.mp h).1
      have hk := Finset.mem_range.mp (Finset.mem_product.mp h).2
      exact Finset.mem_range.mpr (by dsimp [pairIndex]; omega)
    rw [← Finset.sum_fiberwise_of_maps_to hs]
    apply Finset.sum_congr rfl
    intro s hs'
    have h := conv_checked ⟨s,Finset.mem_range.mp hs'⟩
    change conv s = _ at h
    have hcast : (conv s:ℝ) = ∑ p ∈ cells.filter (fun p => pairIndex p = s),
        (massNumerator p.1:ℝ)*(massNumerator p.2:ℝ) := by exact_mod_cast h
    rw [hcast, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
    ring
  have he : (∑ i ∈ Finset.range 32, ∑ k ∈ Finset.range 32,
        residual (pairedExpQ j:ℝ) i k ^ 2*massFloor i*massFloor k) =
      (∑ s ∈ Finset.range 63, (conv s:ℝ)*g s)/((denom:ℝ)^2*10^12) := by
    rw [← hfiber]
    unfold cells
    rw [Finset.sum_product]
    simp_rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    rw [hres]
    unfold massFloor pairIndex
    field_simp [show (denom:ℝ) ≠ 0 by norm_num [denom]]
    <;> ring
  rw [he]
  unfold pairNumer pairDenom
  push_cast
  dsimp [g]
  norm_num [denom]
  ring

private theorem floor_fraction (j : ℕ) :
    triangleJFloorQ j = (floorNumer (numer j):ℚ)/(floorDenom:ℚ) := by
  unfold triangleJFloorQ triangleGainQ
  rw [shape_fraction,error_fraction]
  unfold floorNumer floorDenom
  push_cast
  norm_num [shapeDenom,errorDenom,logDenom,pairDenom,denom]
  ring

private theorem triangle_rows_checked : (List.range 267).all (fun k =>
    let j := 5223+k
    decide (0 ≤ shapeNumer (numer j) ∧ 0 < floorNumer (numer j) ∧
      (D:ℤ)*floorDenom ≤ (upper j:ℤ)*floorNumer (numer j))) = true := by
  decide +kernel

theorem triangle_row_data {j : ℕ} (hj : 5223 ≤ j) (hjt : j ≤ 5489) :
    0 ≤ triangleShapeQ j ∧ 0 < triangleJFloorQ j ∧ (D:ℚ) ≤ (upper j:ℚ)*triangleJFloorQ j := by
  have h := List.all_eq_true.mp triangle_rows_checked (j-5223) (List.mem_range.mpr (by omega))
  have he : 5223+(j-5223)=j := by omega
  have hh : 0 ≤ shapeNumer (numer j) ∧ 0 < floorNumer (numer j) ∧
      (D:ℤ)*floorDenom ≤ (upper j:ℤ)*floorNumer (numer j) := by
    simpa only [he,decide_eq_true_eq] using h
  have hs : 0 ≤ (shapeDenom:ℚ) := by norm_num [shapeDenom,logDenom,denom]
  have hf : 0 < (floorDenom:ℚ) := by norm_num [floorDenom,shapeDenom,errorDenom,logDenom,pairDenom,denom]
  rw [shape_fraction,floor_fraction]
  refine ⟨div_nonneg (by exact_mod_cast hh.1) hs, div_pos (by exact_mod_cast hh.2.1) hf,?_⟩
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hf).mpr (by exact_mod_cast hh.2.2)

end TwinJacobsthal.Pass137

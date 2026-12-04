import Cells107
import Count99

namespace TwinBrunSieve.Certificate107
open Certificate76 Certificate90Fourier MeasureTheory Set
open Certificate99 (side_ratio_cell discrepancy_at_of_sides discrepancy_of_cells)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
theorem cell_side_bound {x y t Z : ℝ} (hx : 0 ≤ x) (hy : 0<y) (hl : 900 ≤ Real.log y)
    (hZ : countAtShift (1257/100) y  ≤  Z) (i : Fin 128)
    (ht : t∈Icc ((i.val:ℝ)/128) ((i.val+1:ℕ)/128)) :
    intervalMass x (t*y)  ≤  (t+(cellCost i.val:ℝ))*Z := by
  let c := row i.val
  let u := max t (1/4000:ℝ)
  let l := Real.log y
  let a : ℝ := c.lo
  let e : ℝ := c.e
  let b : ℝ := (i.val+1:ℕ)/128
  obtain ⟨hq,hsmall,hxq,hlo,hhi,hloMin,hloZero,he,hbase,hder⟩ := rows_valid i
  have hlogs := (rational_log_certificate (x:=rowX i.val) (q:=(row i.val).q)
    (lo:=(row i.val).lo) (hi:=0) (row i.val).k 30 hq hsmall hxq hlo hhi).1
  have haMin : -(83/10:ℝ) ≤ a := by
    have hh := Rat.cast_le (K:=ℝ) |>.mpr hloMin
    push_cast at hh
    exact hh
  have haZero : a ≤ 0 := by dsimp [a,c]; exact_mod_cast hloZero
  have he0 : 0 ≤ e := by dsimp [e,c]; exact_mod_cast he
  have ht0 : 0 ≤ t := (div_nonneg (Nat.cast_nonneg _) (by norm_num)).trans ht.1
  have hb0 : 1/128 ≤ b := by dsimp [b]; push_cast; have := Nat.cast_nonneg (α:=ℝ) i.val; linarith
  have hb1 : b ≤ 1 := by dsimp [b]; rw [div_le_one (by norm_num)]; exact_mod_cast (show i.val+1 ≤ 128 by omega)
  have hu0 : 0<u := (by norm_num : (0:ℝ)<1/4000).trans_le (le_max_right _ _)
  have hub : u ≤ b := max_le ht.2 (by linarith only [hb0])
  have hu1 : u ≤ 1 := hub.trans hb1
  have hrow : (rowX i.val:ℝ) ≤ u := by
    unfold rowX
    split_ifs with hi
    · push_cast; exact le_max_right _ _
    · push_cast
      exact ht.1.trans (le_max_left _ _)
  have hrow0 : (0:ℝ)<rowX i.val := by
    unfold rowX
    split_ifs with hi
    · norm_num
    · push_cast
      exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hi) (by norm_num)
  have hau : a ≤ Real.log u := hlogs.trans (Real.log_le_log hrow0 hrow)
  have hsub : 639 ≤ Real.log (u*y) := by
    rw [Real.log_mul hu0.ne' hy.ne']
    linarith only [hau,haMin,hl]
  have hRatio : u*l*(l+1257/100)/((l+Real.log u)*(l+Real.log u+6189/500))  ≤  u+e := by
    apply side_ratio_cell hl (by linarith only [haMin] : 0<900+a) (by norm_num) (by norm_num)
      haZero hu0 hub hau he0
    · have hh := Rat.cast_le (K:=ℝ) |>.mpr hbase
      push_cast at hh
      dsimp [b,a,e,c]
      convert hh using 1 <;> push_cast <;> ring
    · have hh := Rat.cast_le (K:=ℝ) |>.mpr hder
      push_cast at hh
      dsimp [b,a,e,c]
      convert hh using 1 <;> push_cast <;> ring
  have hl0 : 0<l := by dsimp [l]; linarith only [hl]
  have hden : 0<(l+Real.log u)*(l+Real.log u+6189/500) := by
    have hh : 0<l+Real.log u := by dsimp [l]; linarith only [hl,hau,haMin]
    exact mul_pos hh (by linarith)
  have hC := twinConstant_pos
  have hmodel : 0 ≤ countAtShift (1257/100) y := by unfold countAtShift; positivity
  have hz : 0 ≤ Z := hmodel.trans hZ
  have hmon : intervalMass x (t*y) ≤ intervalMass x (u*y) := by
    unfold intervalMass
    apply Nat.cast_le.mpr
    apply Nat.sub_le_sub_right
    apply Certificate83.count_mono
    exact add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left t (1/4000:ℝ)) hy.le) x
  have hupper := (Certificate99.bootstrap_shift_every_origin hx (mul_pos hu0 hy) hsub).le
  change intervalMass x (u*y)  ≤  _ at hupper
  rw [Real.log_mul hu0.ne' hy.ne',add_comm (Real.log u) (Real.log y)] at hupper
  have hcost : u+e ≤ t+(cellCost i.val:ℝ) := by
    by_cases hi : i.val=0
    · simp only [cellCost,hi,ite_true,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
      change max t (1/4000:ℝ)+e  ≤  t+(((row 0).e:ℝ)+1/4000)
      have heq : e=((row 0).e:ℝ) := by simp [e,c,hi]
      rw [heq]
      have hh : max t (1/4000:ℝ) ≤ t+1/4000 := max_le (by linarith) (by linarith only [ht0])
      linarith only [hh]
    · have hi1 : (1:ℝ) ≤ i.val := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hi)
      have hep : 1/4000 ≤ t := by linarith only [ht.1,hi1]
      simp only [cellCost,hi,ite_false,Rat.cast_add,Rat.cast_zero,add_zero]
      change max t (1/4000:ℝ)+e  ≤  t+e
      rw [max_eq_left hep]
  calc
    _  ≤  intervalMass x (u*y) := hmon
    _  ≤  8*twinConstant*(u*y)/((l+Real.log u)*(l+Real.log u+6189/500)) := hupper
    _ = (u*l*(l+1257/100)/((l+Real.log u)*(l+Real.log u+6189/500)))*countAtShift (1257/100) y := by
      unfold countAtShift
      change _ = _*(8*twinConstant*y/(l*(l+1257/100)))
      have hshift : l+1257/100≠0 := by positivity
      generalize (l+Real.log u)*(l+Real.log u+6189/500)=den at hden ⊢
      generalize l+1257/100=shift at hshift ⊢
      field_simp [hl0.ne',hden.ne',hshift] <;> ring
    _  ≤  (u+e)*countAtShift (1257/100) y := mul_le_mul_of_nonneg_right hRatio hmodel
    _  ≤  (u+e)*Z := mul_le_mul_of_nonneg_left hZ (by positivity)
    _  ≤  _ := mul_le_mul_of_nonneg_right hcost hz

theorem integrated_discrepancy {x y : ℝ} (hx : 0 ≤ x) (hy : 0<y) (hl : 900 ≤ Real.log y)
    (hZ : countAtShift (1257/100) y  ≤  intervalMass x y) :
    twinDiscrepancy x y  ≤  744132/1000000000 := by
  have hC := twinConstant_pos
  have hl0 : 0<Real.log y := by linarith only [hl]
  have hz : 0 < intervalMass x y :=
    (show 0<countAtShift (1257/100) y by unfold countAtShift; positivity).trans_le hZ
  have hm := discrepancy_of_cells (x:=x) (y:=y) (N:=128) (by norm_num)
    (fun i => max (cellCost i:ℝ) (cellCost (127-i):ℝ)) (by
      intro i hi t ht
      have hin : i ≤ 127 := by omega
      have ht0 : 0<t := (div_nonneg (Nat.cast_nonneg _) (by norm_num)).trans_lt ht.1
      have ht1 : t<1 := ht.2.trans_le (by rw [div_le_one (by norm_num)]; exact_mod_cast (show i+1 ≤ 128 by omega))
      have hr : 1-t∈Icc ((127-i:ℕ)/128:ℝ) ((127-i+1:ℕ)/128:ℝ) := by
        push_cast [Nat.cast_sub hin]
        push_cast at ht
        constructor <;> linarith only [ht.1,ht.2]
      exact discrepancy_at_of_sides hx hy ⟨ht0,ht1⟩ hz
        (cell_side_bound hx hy hl hZ ⟨i,hi⟩ ⟨ht.1.le,ht.2.le⟩)
        (cell_side_bound (x:=x+t*y) (by nlinarith only [hx,mul_nonneg ht0.le hy.le]) hy hl
          hZ ⟨127-i,by omega⟩ hr))
  have htot := Rat.cast_le (K:=ℝ) |>.mpr costs_total
  push_cast at htot
  exact hm.trans (by norm_num at htot ⊢; linarith only [htot])
end TwinBrunSieve.Certificate107

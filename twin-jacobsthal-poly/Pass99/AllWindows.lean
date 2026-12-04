import Pass99.W1
import Pass99.W2
import Pass99.W3
import Pass99.W4
import Pass99.W5
import Pass99.W6
import Pass99.W7
import Pass99.W8
import Pass99.Tail
import Pass98.LowerSieve

namespace Subcubic.Pass99
open Pass95 Pass96 Oppermann

def table : Fin 8 → Table
  | 0 => W1.table
  | 1 => W2.table
  | 2 => W3.table
  | 3 => W4.table
  | 4 => W5.table
  | 5 => W6.table
  | 6 => W7.table
  | 7 => W8.table

theorem certified (i : Fin 8) : Certified (table i) (windowTerms i).upperSelberg := by
  fin_cases i
  · exact W1.certified
  · exact W2.certified
  · exact W3.certified
  · exact W4.certified
  · exact W5.certified
  · exact W6.certified
  · exact W7.certified
  · exact W8.certified

theorem table_parameters (i : Fin 8) :
    ((table i).a:ℝ) = siftExponent i ∧ ((table i).k:ℝ) = kTwo i := by
  fin_cases i <;> norm_num [table,siftExponent,kTwo,windowTerms,W1.table,W2.table,W3.table,W4.table,W5.table,W6.table,W7.table,W8.table]

/-- Number of leading bins whose quotient bound still has to be supplied. -/
def remaining : Fin 8 → ℕ
  | 0 => 459
  | 1 => 464
  | 2 => 465
  | 3 => 474
  | _ => 480

private theorem tail_floor_1 : ∀ k : Fin 21,
    ((192/1001 : ℚ)+(424/35)/(2*300))*((W1.table.den (459+k.val))*(9211/100)) ≤ 1 := by
  decide +kernel

private theorem tail_1 {x : ℝ} (hx : 1≤x) (hi : inWindow 0 (X x))
    (j : Fin 480) (hj : 459≤j.val) : CellBound (table 0) 0 x j := by
  have hlow : (10^38:ℝ) ≤ X x := by
    have h := hi.1
    change windowStart ≤ X x at h
    exact le_trans (by norm_num [windowStart]) h
  have hhi : X x ≤ (10^40:ℝ) := hi.2
  have hL := Real.log_le_log (lt_of_lt_of_le (by norm_num) hlow) hhi
  rw [Real.log_pow] at hL
  have hlog : Real.log (X x) ≤ (9211/100:ℝ) := by
    norm_num only [Nat.cast_ofNat] at hL; linarith only [hL, rankin_log_ten_bounds.2]
  have hbase : (300:ℝ) ≤ (10^38:ℝ)^(10/153:ℝ) :=
    (lt_fractional_power_of_power_lt (m := 10) (n := 153) (by norm_num) (by decide) (by norm_num)).le
  have hp := hbase.trans (Real.rpow_le_rpow (by norm_num) hlow (by norm_num))
  have hlen := quotient_length hx hi (show (10/153:ℝ) = 5/9-1/kTwo 0 by norm_num [kTwo,windowTerms]) hp
  apply tail_cell (certified 0) (table_parameters 0).1 (table_parameters 0).2 hx hi
    (by norm_num : (0:ℝ)<300) hlen hlog
  let k : Fin 21 := ⟨j.val-459,by have := j.isLt; omega⟩
  have he : 459+k.val = j.val := by dsimp [k]; omega
  have hq := (Rat.cast_le (K := ℝ)).mpr (tail_floor_1 k)
  rw [he] at hq; push_cast at hq; exact hq

private theorem tail_floor_2 : ∀ k : Fin 16,
    ((192/1001 : ℚ)+(424/35)/(2*400))*((W2.table.den (464+k.val))*(4951/50)) ≤ 1 := by
  decide +kernel

private theorem tail_2 {x : ℝ} (hx : 1≤x) (hi : inWindow 1 (X x))
    (j : Fin 480) (hj : 464≤j.val) : CellBound (table 1) 1 x j := by
  have hlow : (10^40:ℝ) ≤ X x := hi.1
  have hhi : X x ≤ (10^43:ℝ) := hi.2
  have hL := Real.log_le_log (lt_of_lt_of_le (by norm_num) hlow) hhi
  rw [Real.log_pow] at hL
  have hlog : Real.log (X x) ≤ (4951/50:ℝ) := by
    norm_num only [Nat.cast_ofNat] at hL; linarith only [hL, rankin_log_ten_bounds.2]
  have hbase : (400:ℝ) ≤ (10^40:ℝ)^(10/153:ℝ) :=
    (lt_fractional_power_of_power_lt (m := 10) (n := 153) (by norm_num) (by decide) (by norm_num)).le
  have hp := hbase.trans (Real.rpow_le_rpow (by norm_num) hlow (by norm_num))
  have hlen := quotient_length hx hi (show (10/153:ℝ) = 5/9-1/kTwo 1 by norm_num [kTwo,windowTerms]) hp
  apply tail_cell (certified 1) (table_parameters 1).1 (table_parameters 1).2 hx hi
    (by norm_num : (0:ℝ)<400) hlen hlog
  let k : Fin 16 := ⟨j.val-464,by have := j.isLt; omega⟩
  have he : 464+k.val = j.val := by dsimp [k]; omega
  have hq := (Rat.cast_le (K := ℝ)).mpr (tail_floor_2 k)
  rw [he] at hq; push_cast at hq; exact hq

private theorem tail_floor_3 : ∀ k : Fin 15,
    ((192/1001 : ℚ)+(424/35)/(2*640))*((W3.table.den (465+k.val))*(11053/100)) ≤ 1 := by
  decide +kernel

private theorem tail_3 {x : ℝ} (hx : 1≤x) (hi : inWindow 2 (X x))
    (j : Fin 480) (hj : 465≤j.val) : CellBound (table 2) 2 x j := by
  have hlow : (10^43:ℝ) ≤ X x := hi.1
  have hhi : X x ≤ (10^48:ℝ) := hi.2
  have hL := Real.log_le_log (lt_of_lt_of_le (by norm_num) hlow) hhi
  rw [Real.log_pow] at hL
  have hlog : Real.log (X x) ≤ (11053/100:ℝ) := by
    norm_num only [Nat.cast_ofNat] at hL; linarith only [hL, rankin_log_ten_bounds.2]
  have hbase : (640:ℝ) ≤ (10^43:ℝ)^(10/153:ℝ) :=
    (lt_fractional_power_of_power_lt (m := 10) (n := 153) (by norm_num) (by decide) (by norm_num)).le
  have hp := hbase.trans (Real.rpow_le_rpow (by norm_num) hlow (by norm_num))
  have hlen := quotient_length hx hi (show (10/153:ℝ) = 5/9-1/kTwo 2 by norm_num [kTwo,windowTerms]) hp
  apply tail_cell (certified 2) (table_parameters 2).1 (table_parameters 2).2 hx hi
    (by norm_num : (0:ℝ)<640) hlen hlog
  let k : Fin 15 := ⟨j.val-465,by have := j.isLt; omega⟩
  have he : 465+k.val = j.val := by dsimp [k]; omega
  have hq := (Rat.cast_le (K := ℝ)).mpr (tail_floor_3 k)
  rw [he] at hq; push_cast at hq; exact hq

private theorem tail_floor_4 : ∀ k : Fin 6,
    ((192/1001 : ℚ)+(424/35)/(2*790))*((W4.table.den (474+k.val))*(525/4)) ≤ 1 := by
  decide +kernel

private theorem tail_4 {x : ℝ} (hx : 1≤x) (hi : inWindow 3 (X x))
    (j : Fin 480) (hj : 474≤j.val) : CellBound (table 3) 3 x j := by
  have hlow : (10^48:ℝ) ≤ X x := hi.1
  have hhi : X x ≤ (10^57:ℝ) := hi.2
  have hL := Real.log_le_log (lt_of_lt_of_le (by norm_num) hlow) hhi
  rw [Real.log_pow] at hL
  have hlog : Real.log (X x) ≤ (525/4:ℝ) := by
    norm_num only [Nat.cast_ofNat] at hL; linarith only [hL, rankin_log_ten_bounds.2]
  have hbase : (790:ℝ) ≤ (10^48:ℝ)^(55/909:ℝ) :=
    (lt_fractional_power_of_power_lt (m := 55) (n := 909) (by norm_num) (by decide) (by norm_num)).le
  have hp := hbase.trans (Real.rpow_le_rpow (by norm_num) hlow (by norm_num))
  have hlen := quotient_length hx hi (show (55/909:ℝ) = 5/9-1/kTwo 3 by norm_num [kTwo,windowTerms]) hp
  apply tail_cell (certified 3) (table_parameters 3).1 (table_parameters 3).2 hx hi
    (by norm_num : (0:ℝ)<790) hlen hlog
  let k : Fin 6 := ⟨j.val-474,by have := j.isLt; omega⟩
  have he : 474+k.val = j.val := by dsimp [k]; omega
  have hq := (Rat.cast_le (K := ℝ)).mpr (tail_floor_4 k)
  rw [he] at hq; push_cast at hq; exact hq

theorem tail_cells (i : Fin 8) {x : ℝ} (hx : 1≤x) (hi : inWindow i (X x))
    (j : Fin 480) (hj : remaining i ≤ j.val) : CellBound (table i) i x j := by
  fin_cases i
  · exact tail_1 hx hi j hj
  · exact tail_2 hx hi j hj
  · exact tail_3 hx hi j hj
  · exact tail_4 hx hi j hj
  all_goals change 480 ≤ j.val at hj; have := j.isLt; omega

def RemainingQuotientCells : Prop := ∀ i : Fin 8, ∀ x : ℝ, 1≤x → inWindow i (X x) →
  ∀ j : Fin 480, j.val < remaining i → CellBound (table i) i x j

theorem upper_deletion_of_remaining (hm : PartialMertensInput 100000 (7/25000))
    (h : RemainingQuotientCells) : UpperDeletionInput := by
  intro i x hx hi
  apply deletion_of_cells (certified i) (table_parameters i).1 (table_parameters i).2 hm _ hx hi
  intro y hy hwin j
  by_cases hj : j.val < remaining i
  · exact h i y hy hwin j hj
  · exact tail_cells i hy hwin j (le_of_not_gt hj)

theorem count_floor_of_remaining {F f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hext : PublishedExtendedSieveForms Real.eulerMascheroniConstant F f)
    (hM : MertensLowerInput Real.eulerMascheroniConstant)
    (hp : PartialMertensInput 100000 (7/25000)) (hC : LowerCoefficientInput C₂)
    (hsq : PrimeSquareIntervalInput) (hpi : PrimeCountingInput)
    (hcells : RemainingQuotientCells) {x : ℝ} (hx : 1≤x) (hs : windowStart ≤ X x) :
    (4862440/100000000:ℝ)*countScale x < (witnessSet x).ncard :=
  Pass98.count_floor_of_upper_deletion hlower hext hM hp hC hsq hpi
    (upper_deletion_of_remaining hp hcells) hx hs

end Subcubic.Pass99

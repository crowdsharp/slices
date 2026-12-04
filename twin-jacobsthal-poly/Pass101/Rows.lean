import Pass101.RowGroup0
import Pass101.RowGroup1
import Pass101.RowGroup2
import Pass101.RowGroup3
import Pass101.RowGroup4
import Pass101.RowGroup5
import Pass101.RowGroup6
import Pass101.RowGroup7
import Pass101.RowData
import Pass101.Bonferroni
import Pass101.Mod30030

namespace Subcubic.Pass101
open Pass100 Wheel210 RowData
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem checkedRows : GoodRange 0 128 :=
  (RowData.join (RowData.join (RowData.join rowGroup0 rowGroup1) (RowData.join rowGroup2 rowGroup3)) (RowData.join (RowData.join rowGroup4 rowGroup5) (RowData.join rowGroup6 rowGroup7)))

theorem row_bounds (k : ℕ) (hk : k≤128) :
    Bounds (row k).modulus d e (row k).lower (row k).upper (a k) (b k) := by
  induction k with
  | zero =>
    have h := bounds_of_wheel Mod30030.wheel.bound
    convert h using 1 <;> decide +kernel
  | succ k ih =>
    obtain ⟨hQ,hp,hcop,hmax,hl,hu⟩ := (checkedRows k (Nat.zero_le _) (by omega)).1
    have h := (ih (by omega)).step hp hcop hmax hl hu
    have ha : a (k+1) = a k+e := by unfold a; push_cast; ring
    have hb : b (k+1) = b k+a k := by unfold a b; push_cast; ring
    rw [hQ,ha,hb]; exact h

private theorem upper_pos (k : Fin 129) : 0 ≤ (row k).upper := by
  by_cases h : k.val<128
  · exact (checkedRows k.val (Nat.zero_le _) h).2
  · have he : k.val=128 := by have := k.isLt; omega
    rw [he]; decide +kernel

def family (n : ℕ) : Majorant :=
  let k := min n 128
  (row_bounds k (Nat.min_le_right ..)).majorant
    (upper_pos ⟨k,by dsimp [k]; omega⟩) (by unfold b e; positivity)

end Subcubic.Pass101

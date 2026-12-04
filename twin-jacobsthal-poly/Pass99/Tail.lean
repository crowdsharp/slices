import Pass99.Deletion
import Pass99.QuotientWheel

namespace Subcubic.Pass99
open Pass95 Pass96 Oppermann Finset

/-- The exact cell assertion used for a single quotient prime. -/
def CellBound (t : Table) (i : Fin 8) (x : ℝ) (j : Fin 480) : Prop :=
  ∀ p ∈ primeWindow ((X x)^((t.b j:ℚ):ℝ)) ((X x)^((t.b (j+1:ℕ):ℚ):ℝ)),
    ((siftedSet (divisibleSet (board x) p) (level i x)).card:ℝ)*p*
      (t.den j:ℝ)*Real.log (X x) ≤ U x-X x

theorem tail_cell {t : Table} {i : Fin 8} {x M H : ℝ} {j : Fin 480}
    (hc : Certified t (windowTerms i).upperSelberg)
    (ha : (t.a:ℝ)=siftExponent i) (hk : (t.k:ℝ)=kTwo i)
    (hx : 1≤x) (hi : inWindow i (X x)) (hM : 0<M)
    (hwide : (2*M)*top i x ≤ U x-X x) (hlog : Real.log (X x) ≤ H)
    (hD : (192/1001 + (424/35)/(2*M))*((t.den j:ℝ)*H) ≤ 1) :
    CellBound t i x j := by
  intro p hp
  have hv : 1<X x := lt_of_lt_of_le (by norm_num [windowStart]) (window_start_le hi)
  have hd := Rat.cast_pos (K := ℝ) |>.mpr (hc.cells j).1
  have hδ := Rat.cast_pos (K := ℝ) |>.mpr hc.step_pos
  have hb (n : ℕ) : ((t.b n:ℚ):ℝ) = gridPoint (t.a:ℝ) (t.step:ℝ) n := by simp [Table.b,gridPoint]
  have hpp := mem_primeWindow.mp hp
  have hzp : level i x ≤ p := by
    unfold level; rw [← ha]
    apply le_trans _ hpp.2.1
    rw [hb]; exact Real.rpow_le_rpow_of_exponent_le hv.le (gridPoint_start_le _ hδ.le _)
  have hpy : (p:ℝ) ≤ top i x := by
    apply hpp.2.2.le.trans
    unfold top; rw [← hk]
    have he : gridPoint (t.a:ℝ) (t.step:ℝ) 480 = 1/(t.k:ℝ) := by rw [← hb,hc.last]; push_cast; rfl
    rw [hb,← he]
    exact Real.rpow_le_rpow_of_exponent_le hv.le (gridPoint_mono hδ.le (by have := j.isLt; omega))
  have hpwidth := (mul_le_mul_of_nonneg_left hpy (by positivity : 0≤2*M)).trans hwide
  have hpbound : (p:ℝ) ≤ (U x-X x)/(2*M) := (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm (p:ℝ) (2*M)] using hpwidth)
  have h := wheel_on_board hx hi hpp.1 hzp
  have h1 := h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hpbound (by norm_num : (0:ℝ)≤424/35)) _)
  let n : ℝ := (siftedSet (divisibleSet (board x) p) (level i x)).card
  have hh : n*p ≤ (U x-X x)*(192/1001+(424/35)/(2*M)) := by convert h1 using 1 <;> ring
  have hw := uniform_power_interval_width (base_large hx (window_start_le hi)) (by norm_num : (2:ℝ)≤9/4)
  change 2 ≤ U x-X x at hw
  have h2 := mul_le_mul hh (mul_le_mul_of_nonneg_left hlog hd.le)
    (mul_nonneg hd.le (Real.log_pos hv).le)
    (mul_nonneg (by linarith only [hw]) (by positivity))
  have h3 := mul_le_mul_of_nonneg_left hD (show 0≤U x-X x by linarith only [hw])
  change n*p*_ * _ ≤ _
  simpa only [mul_assoc,mul_one] using (h2.trans (by simpa only [mul_assoc,mul_one] using h3))

end Subcubic.Pass99

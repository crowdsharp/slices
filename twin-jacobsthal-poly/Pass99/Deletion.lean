import Pass96.CountReduction
import Pass99.Budget
import Subcubic.Wheel210DeletionGrid

namespace Subcubic.Pass99
open Pass95 Pass96 Oppermann Finset

/-- Per-prime Selberg estimate on the actual quotient interval. The width is
the original real interval width; prime bin endpoints are half-open. -/
def QuotientCells (t : Table) (i : Fin 8) : Prop := ∀ x : ℝ, 1≤x → inWindow i (X x) →
  ∀ j : Fin 480, ∀ p ∈ primeWindow ((X x)^((t.b j:ℚ):ℝ)) ((X x)^((t.b (j+1:ℕ):ℚ):ℝ)),
    ((siftedSet (divisibleSet (board x) p) (level i x)).card:ℝ)*p*
      (t.den j:ℝ)*Real.log (X x) ≤ U x-X x

private theorem charge_le {w c p d r l ψ S : ℝ}
    (hp : 0<p) (hd : 0<d) (hw : 0≤w) (hr : 0≤r) (hS : 0≤S)
    (hc : c*p*d ≤ r*S) (hl : w≤l) (hψ : r*l ≤ 2*ψ*d) :
    w*c ≤ (2*S)*(ψ*(1/p)) := by
  have h1 := mul_le_mul_of_nonneg_left hc hw
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hr) hS
  have h3 := mul_le_mul_of_nonneg_right hψ hS
  apply (mul_le_mul_iff_of_pos_right (mul_pos hp hd)).mp
  calc
    _ = w*(c*p*d) := by ring
    _ ≤ w*(r*S) := h1
    _ = r*w*S := by ring
    _ ≤ r*l*S := h2
    _ ≤ (2*ψ*d)*S := h3
    _ = _ := by field_simp; ring

theorem deletion_of_cells {t : Table} {i : Fin 8}
    (hc : Certified t (windowTerms i).upperSelberg)
    (ha : (t.a:ℝ) = siftExponent i) (hk : (t.k:ℝ) = kTwo i)
    (hm : PartialMertensInput 100000 (7/25000)) (hcell : QuotientCells t i)
    {x : ℝ} (hx : 1≤x) (hi : inWindow i (X x)) :
    weightedDeletion i x ≤ 2*((windowTerms i).upperSelberg:ℝ)*countScale x := by
  let v := X x
  let b := gridPoint (t.a:ℝ) (t.step:ℝ)
  have hb (j : ℕ) : b j = (t.b j:ℝ) := by simp [b,gridPoint,Table.b]
  have hv : 1 < v := lt_of_lt_of_le (by norm_num [windowStart]) (window_start_le hi)
  have hlog := Real.log_pos hv
  have hS := (scale_pos hx (window_start_le hi)).le
  have hδ : (0:ℝ)<t.step := Rat.cast_pos.mpr hc.step_pos
  have hk' : (0:ℝ)<t.k := Rat.cast_pos.mpr hc.k_pos
  have hend : b 480 = 1/(t.k:ℝ) := by rw [hb, hc.last]; push_cast; rfl
  have hz : 100000 ≤ v^(t.a:ℝ) := by
    rw [ha]; exact le_trans (by norm_num) (window_sifting_level i hi).le
  have hlength : U x-X x ≤ rho*derivative x := by
    have hg := (uniform_power_increment_bounds (base_large hx (window_start_le hi))
      (by norm_num : (2:ℝ)≤9/4) (by norm_num)).2.le
    have hd : 0 ≤ derivative x := mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
    change _ ≤ derivative x*(1+1/10^15) at hg
    change (x+1)^(9/4:ℝ)-1-X x ≤ _
    unfold rho; linarith only [hg,hd]
  have hcharge (j : ℕ) (hj : j<480) (p : ℕ) (hp : p ∈ primeWindow (v^(b j)) (v^(b (j+1)))) :
      logWeight (top i x) p * (siftedSet (divisibleSet (board x) p) (level i x)).card ≤
        (2*countScale x)*((t.w j:ℝ)*(1/p)) := by
    have hq := hc.cells ⟨j,hj⟩
    have hden : (0:ℝ)<t.den j := Rat.cast_pos.mpr hq.1
    have hpp := mem_primeWindow.mp hp
    have hpos : (0:ℝ)<p := by exact_mod_cast hpp.1.pos
    have hy : top i x = v^(1/(t.k:ℝ)) := by rw [hk]
    have hbtop : b (j+1) ≤ 1/(t.k:ℝ) := hend ▸ gridPoint_mono hδ.le (by omega : j+1≤480)
    have hn : 0 ≤ logWeight (top i x) p := by
      rw [hy]
      exact logWeight_nonneg (Real.one_lt_rpow hv (one_div_pos.mpr hk'))
        (mem_primeWindow.mpr ⟨hpp.1,hpp.2.1,hpp.2.2.trans_le (Real.rpow_le_rpow_of_exponent_le hv.le hbtop)⟩)
    have hraw := hcell x hx hi ⟨j,hj⟩ p (by simpa only [← hb] using hp)
    have hcp := (le_div_iff₀ hlog).mpr (hraw.trans hlength)
    rw [mul_div_assoc] at hcp
    have hψ := (Rat.cast_le (K := ℝ)).mpr hq.2.2.1
    push_cast at hψ
    apply charge_le (l := 1-(t.k:ℝ)*b j) hpos hden hn (by norm_num [rho] : (0:ℝ)≤rho) hS hcp
    · rw [hy]; exact Wheel210.logWeight_le_exponent_left hv hk' hp
    · rw [hb]; exact hψ
  have hbnd := reciprocal_budget hc hm hv hz
  unfold weightedDeletion
  change (∑ p ∈ primeWindow (level i x) (top i x), _) ≤ _
  rw [show level i x = v^(t.a:ℝ) by rw [ha],
      show top i x = v^(b 480) by rw [hend,hk],
      sum_primeWindow_grid hv hδ.le]
  calc
    _ ≤ ∑ j ∈ range 480, (2*countScale x)*((t.w j:ℝ)*primeCellMass v t.a t.step j) := by
      apply sum_le_sum
      intro j hj
      unfold primeCellMass
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro p hp
      simpa only [hend,hk,ha,top,level] using hcharge j (mem_range.mp hj) p hp
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hbnd (mul_nonneg (by norm_num : (0:ℝ)≤2) hS)
      convert h using 1 <;> ring

end Subcubic.Pass99

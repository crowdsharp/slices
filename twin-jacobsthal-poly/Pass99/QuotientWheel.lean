import Pass96.CountReduction
import Subcubic.Wheel210QuotientBoards

namespace Subcubic.Pass99
open Pass95 Pass96 Oppermann Finset Wheel210

/-- Remove multiples of 11 and 13 from the mod-210 quotient interval. All four
open-interval endpoints are covered by the inherited discrepancy estimate. -/
theorem wheel_quotient_card {A B z : ℝ} (ha : 0≤A) (hab : A<B) (hz : 13<z) :
    ((siftedSet (openInterval 210 A B) z).card:ℝ) ≤ (192/1001)*(B-A)+424/35 := by
  classical
  let T := openInterval 210 A B
  let F := fun d : ℕ => T.filter (fun n => d ∣ n)
  have hdis : Disjoint (siftedSet T z) (F 11 ∪ F 13) := by
    apply disjoint_left.mpr
    intro n hn h
    have hs := (mem_filter.mp hn).2
    obtain h | h := mem_union.mp h
    · exact hs 11 (by norm_num) (by norm_num; linarith only [hz]) (mem_filter.mp h).2
    · exact hs 13 (by norm_num) hz (mem_filter.mp h).2
  have hsub : siftedSet T z ∪ (F 11 ∪ F 13) ⊆ T := by
    intro n h
    rcases mem_union.mp h with h | h
    · exact (mem_filter.mp h).1
    rcases mem_union.mp h with h | h <;> exact (mem_filter.mp h).1
  have hi : F 11 ∩ F 13 = F 143 := by
    ext n
    simp only [F,mem_inter,mem_filter]
    constructor
    · rintro ⟨⟨hn,h11⟩,_,h13⟩
      exact ⟨hn, (show Nat.Coprime 11 13 by decide).mul_dvd_of_dvd_of_dvd h11 h13⟩
    · rintro ⟨hn,h143⟩
      exact ⟨⟨hn,dvd_trans (by decide : 11 ∣ 143) h143⟩, hn,dvd_trans (by decide : 13 ∣ 143) h143⟩
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdis] at hc
  have he := card_union_add_card_inter (F 11) (F 13)
  rw [hi] at he
  have hc' : ((siftedSet T z).card:ℝ)+(F 11).card+(F 13).card ≤ (T.card:ℝ)+(F 143).card := by
    exact_mod_cast (show (siftedSet T z).card+(F 11).card+(F 13).card ≤ T.card+(F 143).card by omega)
  have hT := (abs_le.mp (open_interval_discrepancy_210 ha hab)).2
  have h11 := (abs_le.mp (open_multiple_discrepancy_210 (by decide : 0<11) (by decide) ha hab)).1
  have h13 := (abs_le.mp (open_multiple_discrepancy_210 (by decide : 0<13) (by decide) ha hab)).1
  have h143 := (abs_le.mp (open_multiple_discrepancy_210 (by decide : 0<143) (by decide) ha hab)).2
  dsimp [F,T] at hc'
  linarith only [hc',hT,h11,h13,h143]

theorem wheel_on_board {x : ℝ} {i : Fin 8} {p : ℕ} (hx : 1 ≤ x) (hi : inWindow i (X x))
    (hp : p.Prime) (hzp : level i x ≤ p) :
    ((siftedSet (divisibleSet (board x) p) (level i x)).card:ℝ)*p ≤
      (192/1001)*(U x-X x)+(424/35)*p := by
  have hX : 0 ≤ X x := Real.rpow_nonneg (by linarith) _
  have hw := uniform_power_interval_width (base_large hx (window_start_le hi)) (by norm_num : (2:ℝ)≤9/4)
  change 2 ≤ U x - X x at hw
  have hU : X x < U x := by linarith only [hw]
  have hz := window_sifting_level i hi
  change 100003 < level i x at hz
  have hpp : (0:ℝ)<p := by exact_mod_cast hp.pos
  rw [sifted_power_interval_quotient_card (by linarith) hU (by linarith only [hz]) hp hzp]
  have h := wheel_quotient_card (div_nonneg hX hpp.le) ((div_lt_div_iff_of_pos_right hpp).mpr hU)
    (by linarith only [hz] : 13 < level i x)
  have hh := mul_le_mul_of_nonneg_right h hpp.le
  convert hh using 1
  field_simp; ring

/-- A lower bound for quotient length uniform over the top prime of a window. -/
theorem quotient_length {i : Fin 8} {x M g : ℝ} (hx : 1≤x) (hi : inWindow i (X x))
    (hg : g = 5/9 - 1/kTwo i) (hM : M ≤ (X x)^g) :
    (2*M)*top i x ≤ U x-X x := by
  have hb := base_large hx (window_start_le hi)
  have hx0 : 0<x := by linarith only [hx]
  have hv := Real.rpow_pos_of_pos hx0 (9/4:ℝ)
  have hpow : (X x)^(5/9:ℝ) = x^((9/4:ℝ)-1) := by
    unfold X; rw [← Real.rpow_mul hx0.le]; norm_num
  have hder := (uniform_power_increment_bounds hb (by norm_num : (2:ℝ)≤9/4) (by norm_num)).1
  have hbig : (4:ℝ)≤ x^((9/4:ℝ)-1) := by
    have h := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ)≤9/4-1)
    rw [Real.rpow_one] at h; linarith only [h,hb]
  have hmul := mul_le_mul_of_nonneg_right hM (Real.rpow_pos_of_pos hv (1/kTwo i)).le
  rw [← Real.rpow_add hv,hg,sub_add_cancel,hpow] at hmul
  change 2*M*((X x)^(1/kTwo i)) ≤ (x+1)^(9/4:ℝ)-1-x^(9/4:ℝ)
  linarith only [hmul,hder,hbig]

end Subcubic.Pass99

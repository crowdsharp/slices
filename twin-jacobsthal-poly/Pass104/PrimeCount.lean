import Pass96.SquareLoss
import Mathlib.NumberTheory.Primorial

namespace Subcubic.Pass104
open Pass95 Pass96 Oppermann Finset
open scoped BigOperators

/-- The primorial bound controls the large primes. Primes below X^(1/4)
are counted by all positive integers up to that threshold. -/
theorem prime_count {X y z : ℝ} (hx : windowStart≤X) (hy : Real.sqrt X≤y) :
    ((primeWindow z y).card:ℝ) ≤ 7*y/Real.log X := by
  classical
  have hx1 : 1<X := lt_of_lt_of_le (by norm_num [windowStart]) hx
  have hx0 : 0<X := by linarith
  have hl := Real.log_pos hx1
  have hy0 := (Real.sqrt_pos.2 hx0).trans_le hy
  let t := X^(1/4:ℝ)
  let large := (primeWindow z y).filter (fun p : ℕ => t≤(p:ℝ))
  let I := (range (⌊y⌋₊+1)).filter Nat.Prime
  have ht : 0<t := Real.rpow_pos_of_pos hx0 _
  have hsub : large ⊆ I := by
    intro p hp
    obtain ⟨hp',_⟩ := mem_filter.mp hp
    obtain ⟨hp1,_,hp2⟩ := mem_primeWindow.mp hp'
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp2.le)),hp1⟩
  have htot : (∑ p ∈ I, Real.log p) ≤ y*(3/2) := by
    have hlog := Real.log_le_log (show (0:ℝ)<primorial ⌊y⌋₊ by exact_mod_cast primorial_pos _)
      (show (primorial ⌊y⌋₊:ℝ)≤(4:ℝ)^⌊y⌋₊ by exact_mod_cast primorial_le_4_pow ⌊y⌋₊)
    rw [Real.log_pow] at hlog
    have heq : (primorial ⌊y⌋₊:ℝ) = ∏ p ∈ I, (p:ℝ) := by unfold I primorial; push_cast; rfl
    rw [heq,Real.log_prod] at hlog
    · apply hlog.trans
      have h4 : Real.log 4≤3/2 := by
        rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num only [Nat.cast_ofNat]
        linarith only [Window2.log_two_bounds.2]
      exact mul_le_mul (Nat.floor_le hy0.le) h4 (Real.log_nonneg (by norm_num)) hy0.le
    · intro p hp
      exact_mod_cast (mem_filter.mp hp).2.ne_zero
  have hbig : (large.card:ℝ)*Real.log X ≤ 6*y := by
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun p : ℕ => Real.log p)
      (by intro p hp _; exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le))
    have hpoint (p : ℕ) (hp : p∈large) : Real.log X/4 ≤ Real.log p := by
      have h := Real.log_le_log ht (mem_filter.mp hp).2
      dsimp only [t] at h; rw [Real.log_rpow hx0] at h; linarith
    have h := Finset.sum_le_sum hpoint
    simp only [Finset.sum_const,nsmul_eq_mul] at h
    linarith only [h,hs,htot]
  have hb : (8:ℝ)≤X^(1/8:ℝ) := by
    have h0 := (lt_fractional_power_of_power_lt (u := windowStart) (p := (8:ℝ)) (m := 1) (n := 8)
      (by norm_num [windowStart]) (by norm_num) (by norm_num [windowStart])).le
    norm_num only [Nat.cast_one,Nat.cast_ofNat] at h0
    exact h0.trans (Real.rpow_le_rpow (by norm_num [windowStart]) hx (by norm_num : (0:ℝ)≤1/8))
  have hlogsmall : Real.log X≤t := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (1/8:ℝ))
    rw [Real.log_rpow hx0] at h
    have h2 := mul_le_mul_of_nonneg_right hb (Real.rpow_pos_of_pos hx0 (1/8:ℝ)).le
    rw [← Real.rpow_add hx0,show (1/8:ℝ)+1/8=1/4 by norm_num] at h2
    dsimp only [t]; linarith only [h,h2]
  have hsmall : t*Real.log X≤y := by
    apply (mul_le_mul_of_nonneg_left hlogsmall ht.le).trans
    dsimp only [t]; rw [← Real.rpow_add hx0,show (1/4:ℝ)+1/4=1/2 by norm_num,← Real.sqrt_eq_rpow]
    exact hy
  have hcover : primeWindow z y ⊆ Icc 1 ⌊t⌋₊ ∪ large := by
    intro p hp
    by_cases h : t≤(p:ℝ)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_primeWindow.mp hp).1.one_le,Nat.le_floor (le_of_not_ge h)⟩)
  have hc := (card_le_card hcover).trans (card_union_le ..)
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have hc' : ((primeWindow z y).card:ℝ)≤(⌊t⌋₊:ℝ)+large.card := by exact_mod_cast hc
  have hmul := mul_le_mul_of_nonneg_right (hc'.trans (add_le_add_right (Nat.floor_le ht.le) _)) hl.le
  apply (le_div_iff₀ hl).mpr
  linarith only [hmul,hsmall,hbig]

end Subcubic.Pass104

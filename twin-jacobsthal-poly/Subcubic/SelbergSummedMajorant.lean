import Subcubic.SelbergPointwiseMajorant
import Subcubic.SelbergCofactorFormula
import Subcubic.OddSquarefreeCount

/-! Summing the pointwise majorant and applying the proved odd-squarefree
count gives the two finite moments needed for the Euler-product bounds. -/
namespace Subcubic
open scoped BigOperators

theorem selbergPsi_divisor_sum {N : ℕ} (ho : Odd N) (hs : Squarefree N) :
    (∑ d ∈ N.divisors, selbergPsi d) =
      ∏ p ∈ N.primeFactors, ((p:ℝ)+1)/(p-1:ℕ) := by
  rw [← selbergConvolution_eq_of_odd_squarefree ho hs]
  apply Finset.sum_congr rfl
  intro d hd
  have hr := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)
  have hgood : Odd (N/d) ∧ Squarefree (N/d) :=
    ⟨ho.of_dvd_nat hr,hs.squarefree_of_dvd hr⟩
  simp only [oddSquarefreeIndicator, if_pos hgood, mul_one]

theorem oddSelbergUpsilon_eq_weighted_multiples {W : ℝ} (hW : 0 ≤ W) :
    oddSelbergUpsilon W = ∑ d ∈ oddRadicals W, selbergPsi d *
      (((oddRadicals W).filter (fun N => d ∣ N)).card:ℝ) := by
  have h := oddRadicals_sum_multiples hW (fun d _ => selbergPsi d)
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  calc
    oddSelbergUpsilon W = ∑ N ∈ oddRadicals W, ∑ d ∈ N.divisors, selbergPsi d := by
      apply Finset.sum_congr rfl
      intro N hN
      have hn := (mem_oddRadicals hW).mp hN
      exact (selbergPsi_divisor_sum hn.2.2.1 hn.2.2.2).symm
    _ = ∑ d ∈ oddRadicals W, (((oddRadicals W).filter (fun N => d ∣ N)).card:ℝ) *
        selbergPsi d := h.symm
    _ = _ := by apply Finset.sum_congr rfl; intro d hd; ring

theorem oddRadicals_multiples_card_le {W : ℝ} (hW : 0 ≤ W) {d : ℕ}
    (hd : d ∈ oddRadicals W) :
    ((oddRadicals W).filter (fun N => d ∣ N)).card ≤
      oddSquarefreeCount ⌊W/(d:ℝ)⌋₊ := by
  obtain ⟨hd0,_,hdo,hds⟩ := (mem_oddRadicals hW).mp hd
  change ((oddRadicals W).filter (fun N => d ∣ N)).card ≤ (oddRadicals (W/(d:ℝ))).card
  apply Finset.card_le_card_of_injOn (fun N => N/d)
  · intro N hN
    obtain ⟨hN,hdiv⟩ := Finset.mem_filter.mp hN
    have he : d*(N/d) = N := Nat.mul_div_cancel' hdiv
    exact ((oddRadicals_mul_iff hW hd0 hdo hds).mp (he.symm ▸ hN)).1
  · intro N hN M hM he
    change N/d = M/d at he
    have hdN := (Finset.mem_filter.mp hN).2
    have hdM := (Finset.mem_filter.mp hM).2
    calc
      N = d*(N/d) := (Nat.mul_div_cancel' hdN).symm
      _ = d*(M/d) := by rw [he]
      _ = M := Nat.mul_div_cancel' hdM

theorem oddSelbergUpsilon_le_count_majorant {W : ℝ} (hW : 0 ≤ W) :
    oddSelbergUpsilon W ≤ ∑ a ∈ oddRadicals W,
      selbergPsi a * (oddSquarefreeCount ⌊W/(a:ℝ)⌋₊:ℝ) := by
  rw [oddSelbergUpsilon_eq_weighted_multiples hW]
  apply Finset.sum_le_sum
  intro a ha
  apply mul_le_mul_of_nonneg_left _ (selbergPsi_nonneg a)
  exact_mod_cast oddRadicals_multiples_card_le hW ha

theorem oddSelbergUpsilon_le_finite_moments {W : ℝ} (hW : 0 ≤ W) :
    oddSelbergUpsilon W ≤
      (4/9:ℝ)*W*(∑ a ∈ oddRadicals W, selbergPsi a/(a:ℝ)) +
        (8/9:ℝ)*(∑ a ∈ oddRadicals W, selbergPsi a) := by
  apply (oddSelbergUpsilon_le_count_majorant hW).trans
  calc
    (∑ a ∈ oddRadicals W, selbergPsi a * (oddSquarefreeCount ⌊W/(a:ℝ)⌋₊:ℝ)) ≤
        ∑ a ∈ oddRadicals W, selbergPsi a * ((4/9:ℝ)*(W/(a:ℝ))+8/9) := by
      apply Finset.sum_le_sum
      intro a ha
      apply mul_le_mul_of_nonneg_left _ (selbergPsi_nonneg a)
      exact oddSquarefreeCount_real_bound (div_nonneg hW (Nat.cast_nonneg a))
    _ = _ := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      ring

theorem selbergPsi_sum_le_sqrt_moment {W : ℝ} (hW : 0 ≤ W) :
    (∑ a ∈ oddRadicals W, selbergPsi a) ≤
      Real.sqrt W * (∑ a ∈ oddRadicals W, selbergPsi a / Real.sqrt (a:ℝ)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  obtain ⟨ha0,haW,_,_⟩ := (mem_oddRadicals hW).mp ha
  have haR : (0:ℝ) < a := by exact_mod_cast ha0
  have hroot := Real.sqrt_le_sqrt haW
  have hpos := Real.sqrt_pos.mpr haR
  have hmul := mul_le_mul_of_nonneg_left hroot (selbergPsi_nonneg a)
  calc
    selbergPsi a = (selbergPsi a * Real.sqrt (a:ℝ))/Real.sqrt (a:ℝ) := by
      field_simp
    _ ≤ (selbergPsi a * Real.sqrt W)/Real.sqrt (a:ℝ) :=
      div_le_div_of_nonneg_right hmul hpos.le
    _ = Real.sqrt W * (selbergPsi a / Real.sqrt (a:ℝ)) := by ring

theorem oddSelbergUpsilon_le_sqrt_moments {W : ℝ} (hW : 0 ≤ W) :
    oddSelbergUpsilon W ≤
      (4/9:ℝ)*W*(∑ a ∈ oddRadicals W, selbergPsi a/(a:ℝ)) +
        (8/9:ℝ)*Real.sqrt W*(∑ a ∈ oddRadicals W, selbergPsi a/Real.sqrt (a:ℝ)) := by
  have h1 := oddSelbergUpsilon_le_finite_moments hW
  have h2 := selbergPsi_sum_le_sqrt_moment hW
  nlinarith

end Subcubic

import Subcubic.Wheel210SelbergTransform
import Subcubic.Wheel210OpenIntervals
import Subcubic.Wheel210SelbergAlgebra
import Subcubic.SelbergSieveExpansion

/-! The actual conditioned modulo-210 sieve bound, with open endpoints.
Unlike the unconditioned odd sieve, this needs no hypothesis W < z. -/
namespace Subcubic.Wheel210
open scoped BigOperators
open Oppermann

theorem selbergWeight_sum_sifted {W z : ℝ} (hW : 1 ≤ W) {a : ℕ}
    (ha : Sifted z a) : selbergDivisorWeightSum W (selbergWeight W z) a = 1 := by
  have hW0 : 0 ≤ W := by linarith
  have h1 := conditionedRadicals_subset_odd W z (conditionedRadicals_one (z := z) hW)
  have hcop : a.Coprime (sieveProduct z) := sifted_iff_coprime_product.mp ha
  unfold selbergDivisorWeightSum
  rw [Finset.sum_eq_single 1]
  · exact selbergWeight_one hW
  · intro d hd hd1
    by_cases hmem : d ∈ conditionedRadicals W z
    · have hdprod := ((mem_conditionedRadicals hW0).mp hmem).2.2.2.2
      exact False.elim (hd1 (Nat.eq_one_of_dvd_coprimes hcop
        (Finset.mem_filter.mp hd).2 hdprod))
    · exact selbergWeight_eq_zero_of_not_mem hW0 hmem
  · intro hnot
    exact False.elim (hnot (Finset.mem_filter.mpr ⟨h1, one_dvd a⟩))

theorem sifted_card_le_selberg_square {W z : ℝ} (hW : 1 ≤ W) (A : Finset ℕ) :
    ((siftedSet A z).card : ℝ) ≤
      ∑ a ∈ A, (selbergDivisorWeightSum W (selbergWeight W z) a)^2 := by
  classical
  calc
    ((siftedSet A z).card : ℝ) =
        ∑ a ∈ siftedSet A z, (selbergDivisorWeightSum W (selbergWeight W z) a)^2 := by
      have h : ∀ a ∈ siftedSet A z,
          (selbergDivisorWeightSum W (selbergWeight W z) a)^2 = (1 : ℝ) := by
        intro a ha
        rw [selbergWeight_sum_sifted hW (Finset.mem_filter.mp ha).2]
        norm_num
      simp only [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)

theorem selberg_remainder_term_le_constant (u v r C : ℝ) (hr : |r| ≤ C) :
    u*v*r ≤ C*(|u| * |v|) := by
  calc
    u*v*r ≤ |u*v*r| := le_abs_self _
    _ = |u| * |v| * |r| := by simp only [abs_mul]
    _ ≤ |u| * |v| * C := mul_le_mul_of_nonneg_left hr
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by ring

theorem selberg_square_sum_upper_supported (W H C : ℝ) (w : ℕ → ℝ) (A : Finset ℕ)
    (hr : ∀ d ∈ oddRadicals W, ∀ e ∈ oddRadicals W,
      w d ≠ 0 → w e ≠ 0 →
        |((divisibleSet A (d.lcm e)).card : ℝ)-H/(d.lcm e : ℝ)| ≤ C) :
    (∑ a ∈ A, (selbergDivisorWeightSum W w a)^2) ≤
      H*oddSelbergQuadratic W w + C*(∑ d ∈ oddRadicals W, |w d|)^2 := by
  rw [selberg_sieve_square_expansion]
  unfold oddSelbergQuadratic
  simp only [pow_two, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  apply Finset.sum_le_sum
  intro e he
  by_cases hwd : w d = 0
  · simp [hwd]
  by_cases hwe : w e = 0
  · simp [hwe]
  have h := selberg_remainder_term_le_constant (w d) (w e)
    (((divisibleSet A (d.lcm e)).card : ℝ)-H/(d.lcm e : ℝ)) C
    (hr d hd e he hwd hwe)
  simp only [div_eq_mul_inv] at h ⊢
  nlinarith

theorem conditioned_lcm_properties {W z : ℝ} (hW : 0 ≤ W) {d e : ℕ}
    (hd : d ∈ conditionedRadicals W z) (he : e ∈ conditionedRadicals W z) :
    0 < d.lcm e ∧ (d.lcm e).Coprime 210 := by
  obtain ⟨hd0, _, _, hdc, _⟩ := (mem_conditionedRadicals hW).mp hd
  obtain ⟨he0, _, _, hec, _⟩ := (mem_conditionedRadicals hW).mp he
  exact ⟨Nat.lcm_pos hd0 he0,
    (Nat.coprime_mul_iff_left.mpr ⟨hdc, hec⟩).of_dvd_left (Nat.lcm_dvd_mul d e)⟩

theorem open_interval_selberg_square_upper {A B W z : ℝ}
    (hA : 0 ≤ A) (hab : A < B) (hW : 1 ≤ W) :
    (∑ a ∈ openInterval 210 A B, (selbergDivisorWeightSum W (selbergWeight W z) a)^2) ≤
      (8/35)*(B-A)/selbergDenominator W z +
        (106/35)*(conditionedUpsilon W z/selbergDenominator W z)^2 := by
  have hW0 : 0 ≤ W := by linarith
  have h := selberg_square_sum_upper_supported W ((8/35)*(B-A)) (106/35)
    (selbergWeight W z) (openInterval 210 A B) (by
      intro d hd e he hwd hwe
      have hdc : d ∈ conditionedRadicals W z := by
        by_contra hn
        exact hwd (selbergWeight_eq_zero_of_not_mem hW0 hn)
      have hec : e ∈ conditionedRadicals W z := by
        by_contra hn
        exact hwe (selbergWeight_eq_zero_of_not_mem hW0 hn)
      obtain ⟨hl, hc⟩ := conditioned_lcm_properties hW0 hdc hec
      exact open_multiple_discrepancy_210 hl hc hA hab)
  rw [selbergWeight_quadratic hW, selbergWeight_abs_sum_odd hW0] at h
  simpa only [div_eq_mul_inv, mul_one, one_mul] using h

theorem open_interval_selberg_upper_conditioned {A B W z : ℝ}
    (hA : 0 ≤ A) (hab : A < B) (hW : 1 ≤ W) :
    ((siftedSet (openInterval 210 A B) z).card : ℝ) ≤
      (8/35)*(B-A)/selbergDenominator W z +
        (106/35)*(conditionedUpsilon W z/selbergDenominator W z)^2 :=
  (sifted_card_le_selberg_square hW _).trans
    (open_interval_selberg_square_upper hA hab hW)

/-- The manuscript's Selberg bound with the full (unconditioned) Upsilon.
Both J and Upsilon are the explicit finite sums defined in this development. -/
theorem open_interval_selberg_upper {A B W z : ℝ}
    (hA : 0 ≤ A) (hab : A < B) (hW : 1 ≤ W) :
    ((siftedSet (openInterval 210 A B) z).card : ℝ) ≤
      (8/35)*(B-A)/selbergDenominator W z +
        (106/35)*(selbergUpsilon W/selbergDenominator W z)^2 := by
  apply (open_interval_selberg_upper_conditioned hA hab hW).trans
  have hlo : 0 ≤ conditionedUpsilon W z/selbergDenominator W z :=
    div_nonneg (conditionedUpsilon_nonneg W z) (selbergDenominator_nonneg W z)
  have hle : conditionedUpsilon W z/selbergDenominator W z ≤
      selbergUpsilon W/selbergDenominator W z :=
    div_le_div_of_nonneg_right (conditionedUpsilon_le W z) (selbergDenominator_nonneg W z)
  nlinarith

/-- Absorption is now attached to the actual finite sifted set. The separate
numerical Upsilon <= 0.3 W estimate remains an explicit hypothesis. -/
theorem open_interval_selberg_absorbed {A B W z : ℝ}
    (hA : 0 ≤ A) (hab : A < B) (hW : 1 ≤ W)
    (hU : selbergUpsilon W ≤ (3/10)*W) (hWsq : W^2 = (25/162)*(B-A)) :
    ((siftedSet (openInterval 210 A B) z).card : ℝ) <
      (B-A)/((35/8)*selbergDenominator W z-81/100) := by
  apply scaled_selberg_bound (sub_pos.mpr hab) (by linarith)
    (selbergUpsilon_nonneg W) _ hU hWsq (open_interval_selberg_upper hA hab hW)
  have := selbergDenominator_one_le (z := z) hW
  linarith

end Subcubic.Wheel210

import Subcubic.Wheel210SelbergWeights
import Subcubic.SelbergTransform

/-! Möbius inversion and the exact quadratic main term on the conditioned
support. The outer odd-squarefree transform is only a finite ambient space. -/
namespace Subcubic.Wheel210
open scoped BigOperators

theorem conditioned_sum_eq_odd (W z : ℝ) (f : ℕ → ℝ) :
    (∑ d ∈ conditionedRadicals W z, f d) =
      ∑ d ∈ oddRadicals W, if d ∈ conditionedRadicals W z then f d else 0 := by
  classical
  calc
    _ = ∑ d ∈ conditionedRadicals W z,
        if d ∈ conditionedRadicals W z then f d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      simp only [if_pos hd]
    _ = _ := Finset.sum_subset (conditionedRadicals_subset_odd W z)
      (fun d _ hd => if_neg hd)

theorem conditioned_inner_eq_upperSum (W z : ℝ) (d : ℕ) :
    (∑ N ∈ (conditionedRadicals W z).filter (fun N => d ∣ N), (N.totient : ℝ)⁻¹) =
      oddSelbergUpperSum W
        (fun N => if N ∈ conditionedRadicals W z then (N.totient : ℝ)⁻¹ else 0) d := by
  classical
  unfold oddSelbergUpperSum
  rw [← Finset.sum_filter]
  congr 1
  ext N
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hN, hd⟩
    exact ⟨⟨conditionedRadicals_subset_odd W z hN, hd⟩, hN⟩
  · rintro ⟨⟨_, hd⟩, hN⟩
    exact ⟨hN, hd⟩

theorem selbergWeight_transform {W z : ℝ} (hW : 1 ≤ W) {m : ℕ}
    (hm : m ∈ oddRadicals W) :
    oddSelbergTransform W (selbergWeight W z) m =
      if m ∈ conditionedRadicals W z then
        (ArithmeticFunction.moebius m : ℝ)/((m.totient : ℝ)*selbergDenominator W z)
      else 0 := by
  classical
  have hW0 : 0 ≤ W := by linarith
  have hJ : selbergDenominator W z ≠ 0 := ne_of_gt
    (lt_of_lt_of_le (by norm_num) (selbergDenominator_one_le hW))
  unfold oddSelbergTransform
  calc
    (∑ d ∈ (oddRadicals W).filter (fun d => m ∣ d), selbergWeight W z d/(d : ℝ)) =
        (∑ d ∈ (oddRadicals W).filter (fun d => m ∣ d),
          (ArithmeticFunction.moebius d : ℝ)*
            oddSelbergUpperSum W
              (fun N => if N ∈ conditionedRadicals W z then (N.totient : ℝ)⁻¹ else 0) d) /
          selbergDenominator W z := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 := ((mem_oddRadicals hW0).mp (Finset.mem_filter.mp hd).1).1
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      rw [selbergWeight, conditioned_inner_eq_upperSum]
      field_simp only [hdR, hJ]
      <;> ring
    _ = _ := by
      rw [oddSelberg_upper_moebius_inversion hW0 _ hm]
      by_cases hmem : m ∈ conditionedRadicals W z
      · simp only [if_pos hmem, div_eq_mul_inv, mul_inv]
        ring
      · simp [hmem]

theorem selbergWeight_quadratic {W z : ℝ} (hW : 1 ≤ W) :
    oddSelbergQuadratic W (selbergWeight W z) = 1/selbergDenominator W z := by
  classical
  have hW0 : 0 ≤ W := by linarith
  have hJ : selbergDenominator W z ≠ 0 := ne_of_gt
    (lt_of_lt_of_le (by norm_num) (selbergDenominator_one_le hW))
  rw [oddSelbergQuadratic_diagonal hW0]
  calc
    (∑ m ∈ oddRadicals W, (m.totient : ℝ)*(oddSelbergTransform W (selbergWeight W z) m)^2) =
        ∑ m ∈ oddRadicals W,
          if m ∈ conditionedRadicals W z then
            (m.totient : ℝ)⁻¹/(selbergDenominator W z)^2 else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [selbergWeight_transform hW hm]
      by_cases hmem : m ∈ conditionedRadicals W z
      · simp only [if_pos hmem]
        obtain ⟨hm0, _, _, hms⟩ := (mem_oddRadicals hW0).mp hm
        have ht : (m.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm0).ne'
        rw [div_pow, mul_pow, selberg_moebius_sq hms]
        field_simp only [ht, hJ]
        <;> ring
      · simp [hmem]
    _ = (∑ m ∈ conditionedRadicals W z, (m.totient : ℝ)⁻¹) /
          (selbergDenominator W z)^2 := by
      rw [← conditioned_sum_eq_odd, ← Finset.sum_div]
    _ = _ := by
      change selbergDenominator W z / (selbergDenominator W z)^2 = _
      field_simp only [hJ]
      <;> ring

end Subcubic.Wheel210

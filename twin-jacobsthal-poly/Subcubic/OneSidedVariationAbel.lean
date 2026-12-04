import Subcubic.FiniteVariationAbel

/-! Nonnegative, arbitrarily oscillating weights need only one-sided interval
errors. A running minimum removes a nonincreasing part, leaving an error in
[0,E]; centering this residual gives the sharp E/2 variation coefficient. -/
namespace Subcubic
namespace VariationAbel
open scoped BigOperators

noncomputable def prefixMinimum (R : ℕ → ℝ) : ℕ → ℝ
  | 0 => R 0
  | n+1 => min (prefixMinimum R n) (R (n+1))

noncomputable def prefixResidual (R : ℕ → ℝ) (n : ℕ) : ℝ := R n-prefixMinimum R n

theorem prefixMinimum_le_self (R : ℕ → ℝ) (n : ℕ) : prefixMinimum R n ≤ R n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact min_le_right _ _

theorem prefixMinimum_antitone (R : ℕ → ℝ) : Antitone (prefixMinimum R) := by
  exact antitone_nat_of_succ_le (fun n => min_le_left _ _)

theorem prefixMinimum_attained (R : ℕ → ℝ) (n : ℕ) :
    ∃ i ≤ n, prefixMinimum R n = R i := by
  induction n with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    by_cases h : prefixMinimum R n ≤ R (n+1)
    · obtain ⟨i,hi,he⟩ := ih
      exact ⟨i,by omega,by change min (prefixMinimum R n) (R (n+1)) = R i; rw [min_eq_left h]; exact he⟩
    · exact ⟨n+1,le_rfl,by simp only [prefixMinimum, min_eq_right (le_of_not_ge h)]⟩

theorem prefixResidual_nonneg (R : ℕ → ℝ) (n : ℕ) : 0 ≤ prefixResidual R n :=
  sub_nonneg.mpr (prefixMinimum_le_self R n)

theorem prefixResidual_le_interval_error (R : ℕ → ℝ) (N : ℕ) {E : ℝ}
    (hE : 0 ≤ E) (herr : ∀ i j : ℕ, i < j → j ≤ N → R j-R i ≤ E)
    {k : ℕ} (hk : k ≤ N) : prefixResidual R k ≤ E := by
  obtain ⟨i,hi,he⟩ := prefixMinimum_attained R k
  unfold prefixResidual
  rw [he]
  rcases lt_or_eq_of_le hi with h | rfl
  · exact herr i k h hk
  · simpa using hE

theorem centered_prefixResidual_abs_le (R : ℕ → ℝ) (N : ℕ) {E : ℝ}
    (hE : 0 ≤ E) (herr : ∀ i j : ℕ, i < j → j ≤ N → R j-R i ≤ E)
    {k : ℕ} (hk : k ≤ N) : |prefixResidual R k-E/2| ≤ E/2 := by
  have hl := prefixResidual_nonneg R k
  have hu := prefixResidual_le_interval_error R N hE herr hk
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem weighted_increments_le_residual (w R : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i ≤ n, 0 ≤ w i) :
    (∑ i ∈ Finset.range (n+1), w i*(R (i+1)-R i)) ≤
      ∑ i ∈ Finset.range (n+1), w i*(prefixResidual R (i+1)-prefixResidual R i) := by
  apply Finset.sum_le_sum
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hm := mul_nonpos_of_nonneg_of_nonpos (hw i hin)
    (sub_nonpos.mpr (prefixMinimum_antitone R (Nat.le_succ i)))
  calc
    _ = w i*(prefixResidual R (i+1)-prefixResidual R i)+
        w i*(prefixMinimum R (i+1)-prefixMinimum R i) := by
      unfold prefixResidual
      ring
    _ ≤ _ := by linarith only [hm]

/-- All contiguous interval errors suffice; no weight monotonicity or
absolute cumulative-error bound is assumed. -/
theorem weighted_error_le_half_variation (w R : ℕ → ℝ) (n : ℕ) {E : ℝ}
    (hE : 0 ≤ E) (hw : ∀ i ≤ n, 0 ≤ w i)
    (herr : ∀ i j : ℕ, i < j → j ≤ n+1 → R j-R i ≤ E) :
    (∑ i ∈ Finset.range (n+1), w i*(R (i+1)-R i)) ≤
      (E/2)*boundaryVariation w n := by
  have h := (le_abs_self _).trans (weighted_error_le_variation w
    (fun i => prefixResidual R i-E/2) n (fun i hi =>
      centered_prefixResidual_abs_le R (n+1) hE herr hi))
  have he : (∑ i ∈ Finset.range (n+1),
      w i*((prefixResidual R (i+1)-E/2)-(prefixResidual R i-E/2))) =
      ∑ i ∈ Finset.range (n+1), w i*(prefixResidual R (i+1)-prefixResidual R i) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he] at h
  exact (weighted_increments_le_residual w R n hw).trans h

theorem weighted_bins_upper_of_interval_error (w A F d : ℕ → ℝ) (n : ℕ) {E : ℝ}
    (hE : 0 ≤ E) (hw : ∀ i ≤ n, 0 ≤ w i)
    (herr : ∀ i j : ℕ, i < j → j ≤ n+1 → A j-A i ≤ F j-F i+E)
    (hmain : ∀ i ≤ n, F (i+1)-F i ≤ d i) :
    (∑ i ∈ Finset.range (n+1), w i*(A (i+1)-A i)) ≤
      (∑ i ∈ Finset.range (n+1), w i*d i)+(E/2)*boundaryVariation w n := by
  have he := weighted_error_le_half_variation w (fun i => A i-F i) n hE hw (by
    intro i j hij hj
    have h := herr i j hij hj
    dsimp only
    linarith only [h])
  have hid := weighted_increment_error w A F 0 n
  simp only [sub_zero] at hid
  rw [← hid] at he
  have hm : (∑ i ∈ Finset.range (n+1), w i*(F (i+1)-F i)) ≤
      ∑ i ∈ Finset.range (n+1), w i*d i := by
    apply Finset.sum_le_sum
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact mul_le_mul_of_nonneg_left (hmain i hin) (hw i hin)
  linarith only [he,hm]

/-- The half-variation coefficient is attained even for nonmonotone weights. -/
theorem half_variation_oscillating_sharp {E : ℝ} (hE : 0 ≤ E) :
    let R := fun i : ℕ => if i ≤ 1 then (0 : ℝ) else E
    let w := fun i : ℕ => if i = 1 then (3 : ℝ) else 1
    (∀ i j : ℕ, i < j → j ≤ 3 → R j-R i ≤ E) ∧
      (∑ i ∈ Finset.range 3, w i*(R (i+1)-R i)) = (E/2)*boundaryVariation w 2 := by
  dsimp only
  constructor
  · intro i j hij hj
    split_ifs <;> linarith only [hE]
  · rw [boundaryVariation_oscillating_example]
    norm_num [Finset.sum_range_succ]
    ring

end VariationAbel
end Subcubic

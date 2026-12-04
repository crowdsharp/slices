import Subcubic.SelbergMobius
import Subcubic.SelbergQuadratic

/-! Normalization, inversion, and the transform of the explicit weights.
The signed y-coordinate uses mu(m), not mu(m)^2. -/
namespace Subcubic
open scoped BigOperators

theorem oddSelbergTransform_normalization {W : ℝ} (hW : 1 ≤ W) (w : ℕ → ℝ) :
    (∑ m ∈ oddRadicals W, (ArithmeticFunction.moebius m:ℝ)*oddSelbergTransform W w m) =
      w 1 := by
  have hW0 : 0 ≤ W := by linarith
  have h1 : 1 ∈ oddRadicals W := (mem_oddRadicals hW0).mpr
    ⟨by norm_num,by simpa using hW,by decide,by norm_num⟩
  unfold oddSelbergTransform
  simp only [Finset.mul_sum]
  rw [oddRadicals_sum_multiples hW0]
  simp only [← Finset.sum_mul, selberg_moebius_divisor_sum]
  simpa [h1] using (Finset.sum_ite_eq' (oddRadicals W) 1 (fun d => w d/(d:ℝ)))

theorem oddSelbergTransform_inversion {W : ℝ} (hW : 0 ≤ W) (w : ℕ → ℝ)
    {d : ℕ} (hd : d ∈ oddRadicals W) :
    (∑ m ∈ (oddRadicals W).filter (fun m => d ∣ m),
      (ArithmeticFunction.moebius m:ℝ)*oddSelbergTransform W w m) =
        (ArithmeticFunction.moebius d:ℝ)*(w d/(d:ℝ)) :=
  oddSelberg_upper_moebius_inversion hW (fun m => w m/(m:ℝ)) hd

theorem oddSelbergTransform_injective {W : ℝ} (hW : 0 ≤ W) {w v : ℕ → ℝ}
    (heq : ∀ m ∈ oddRadicals W, oddSelbergTransform W w m = oddSelbergTransform W v m) :
    ∀ d ∈ oddRadicals W, w d = v d := by
  intro d hd
  obtain ⟨hd0,_,_,hds⟩ := (mem_oddRadicals hW).mp hd
  have hmu : (ArithmeticFunction.moebius d:ℝ) ≠ 0 := by
    have h := selberg_moebius_sq hds
    intro hz
    rw [hz] at h
    norm_num at h
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  have h : (ArithmeticFunction.moebius d:ℝ)*(w d/(d:ℝ)) =
      (ArithmeticFunction.moebius d:ℝ)*(v d/(d:ℝ)) := by
    rw [← oddSelbergTransform_inversion hW w hd, ← oddSelbergTransform_inversion hW v hd]
    apply Finset.sum_congr rfl
    intro m hm
    rw [heq m (Finset.mem_filter.mp hm).1]
  exact (div_left_inj' hdR).mp (mul_left_cancel₀ hmu h)

theorem oddSelbergWeight_transform {W : ℝ} (hW : 1 ≤ W) {m : ℕ}
    (hm : m ∈ oddRadicals W) :
    oddSelbergTransform W (oddSelbergWeight W) m =
      (ArithmeticFunction.moebius m:ℝ)/((m.totient:ℝ)*oddSelbergDenominator W) := by
  have hW0 : 0 ≤ W := by linarith
  have hJ : oddSelbergDenominator W ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (oddSelbergDenominator_one_le hW))
  unfold oddSelbergTransform
  calc
    (∑ d ∈ (oddRadicals W).filter (fun d => m ∣ d), oddSelbergWeight W d/(d:ℝ)) =
        (∑ d ∈ (oddRadicals W).filter (fun d => m ∣ d),
          (ArithmeticFunction.moebius d:ℝ)*
            oddSelbergUpperSum W (fun N => (N.totient:ℝ)⁻¹) d)/oddSelbergDenominator W := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 := ((mem_oddRadicals hW0).mp (Finset.mem_filter.mp hd).1).1
      have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      unfold oddSelbergWeight oddSelbergUpperSum
      field_simp only [hdR,hJ]
      <;> ring
    _ = _ := by
      rw [oddSelberg_upper_moebius_inversion hW0 _ hm]
      simp only [div_eq_mul_inv,mul_inv]
      ring

noncomputable def oddSelbergY (W : ℝ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  (ArithmeticFunction.moebius m:ℝ)*(m.totient:ℝ)*oddSelbergTransform W w m

theorem oddSelbergY_normalization {W : ℝ} (hW : 1 ≤ W) (w : ℕ → ℝ) :
    (∑ m ∈ oddRadicals W, oddSelbergY W w m/(m.totient:ℝ)) = w 1 := by
  rw [← oddSelbergTransform_normalization hW w]
  apply Finset.sum_congr rfl
  intro m hm
  have hm0 := ((mem_oddRadicals (by linarith : 0 ≤ W)).mp hm).1
  have ht : (m.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm0).ne'
  unfold oddSelbergY
  field_simp only [ht]
  <;> ring

theorem oddSelbergY_optimal_value {W : ℝ} (hW : 1 ≤ W) {m : ℕ}
    (hm : m ∈ oddRadicals W) :
    oddSelbergY W (oddSelbergWeight W) m = 1/oddSelbergDenominator W := by
  obtain ⟨hm0,_,_,hms⟩ := (mem_oddRadicals (by linarith : 0 ≤ W)).mp hm
  have ht : (m.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm0).ne'
  unfold oddSelbergY
  rw [oddSelbergWeight_transform hW hm]
  have hmu := selberg_moebius_sq hms
  have hJ : oddSelbergDenominator W ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (oddSelbergDenominator_one_le hW))
  calc
    _ = (ArithmeticFunction.moebius m:ℝ)^2/oddSelbergDenominator W := by
      field_simp only [ht,hJ]
      <;> ring
    _ = _ := by rw [hmu]

end Subcubic

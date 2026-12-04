import Subcubic.SelbergWeightMass

/-! Exact diagonalization of the Selberg quadratic form. -/
namespace Subcubic
open scoped BigOperators

noncomputable def oddSelbergTransform (W : ℝ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ (oddRadicals W).filter (fun d => m ∣ d), w d/(d:ℝ)

noncomputable def oddSelbergQuadratic (W : ℝ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ oddRadicals W, ∑ e ∈ oddRadicals W, w d*w e/(d.lcm e:ℝ)

theorem selberg_gcd_totient_sum {W : ℝ} (hW : 0 ≤ W) {d e : ℕ}
    (hd : d ∈ oddRadicals W) :
    (∑ m ∈ (oddRadicals W).filter (fun m => m ∣ d ∧ m ∣ e), (m.totient:ℝ)) =
      (d.gcd e:ℝ) := by
  have hg := oddRadicals_divisor_closed hW hd (Nat.gcd_dvd_left d e)
  have heq : (oddRadicals W).filter (fun m => m ∣ d ∧ m ∣ e) = (d.gcd e).divisors := by
    simp only [← Nat.dvd_gcd_iff]
    exact oddRadicals_filter_dvd hW hg
  rw [heq, ← Nat.cast_sum, Nat.sum_totient]

theorem selberg_lcm_kernel {W : ℝ} (hW : 0 ≤ W) {d e : ℕ}
    (hd : d ∈ oddRadicals W) (he : e ∈ oddRadicals W) :
    (1:ℝ)/(d.lcm e:ℝ) =
      (∑ m ∈ (oddRadicals W).filter (fun m => m ∣ d ∧ m ∣ e), (m.totient:ℝ)) /
        ((d:ℝ)*(e:ℝ)) := by
  rw [selberg_gcd_totient_sum hW hd]
  have hd0 := ((mem_oddRadicals hW).mp hd).1
  have he0 := ((mem_oddRadicals hW).mp he).1
  have hl : (d.lcm e:ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hd0 he0).ne'
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  have heR : (e:ℝ) ≠ 0 := by exact_mod_cast he0.ne'
  have hg : (d.gcd e:ℝ)*(d.lcm e:ℝ) = (d:ℝ)*(e:ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm d e
  field_simp
  nlinarith

theorem selberg_sum_triple_swap (s : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ m ∈ s, ∑ d ∈ s, ∑ e ∈ s, f m d e) =
      ∑ d ∈ s, ∑ e ∈ s, ∑ m ∈ s, f m d e := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_comm]

theorem oddSelbergQuadratic_diagonal {W : ℝ} (hW : 0 ≤ W) (w : ℕ → ℝ) :
    oddSelbergQuadratic W w =
      ∑ m ∈ oddRadicals W, (m.totient:ℝ)*(oddSelbergTransform W w m)^2 := by
  symm
  simp only [oddSelbergTransform, pow_two, Finset.sum_filter,
    Finset.sum_mul, Finset.mul_sum]
  rw [selberg_sum_triple_swap]
  unfold oddSelbergQuadratic
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  calc
    (∑ m ∈ oddRadicals W, (m.totient:ℝ)*
      ((if m ∣ e then w e/(e:ℝ) else 0)*(if m ∣ d then w d/(d:ℝ) else 0))) =
        w d*w e*((∑ m ∈ (oddRadicals W).filter (fun m => m ∣ d ∧ m ∣ e),
          (m.totient:ℝ))/((d:ℝ)*(e:ℝ))) := by
      simp only [Finset.sum_filter, Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      by_cases hmd : m ∣ d <;> by_cases hme : m ∣ e <;> simp [hmd,hme,div_eq_mul_inv,mul_inv] <;> ring
    _ = w d*w e/(d.lcm e:ℝ) := by rw [← selberg_lcm_kernel hW hd he]; ring

theorem oddSelbergQuadratic_nonneg {W : ℝ} (hW : 0 ≤ W) (w : ℕ → ℝ) :
    0 ≤ oddSelbergQuadratic W w := by
  rw [oddSelbergQuadratic_diagonal hW]
  exact Finset.sum_nonneg (fun m _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

end Subcubic

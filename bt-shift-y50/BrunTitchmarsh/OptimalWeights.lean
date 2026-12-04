import BrunTitchmarsh.SieveWeights
import BrunTitchmarsh.WheelSieve

/-! Reconstruct the minimizing weights by exact Möbius cancellation. -/
namespace BrunTitchmarsh
open Finset

theorem divisors_multiple_image {r t : ℕ} (hr : 0 < r) (ht : 0 < t) :
    (r * t).divisors.filter (fun d => r ∣ d) = t.divisors.image (fun k => r * k) := by
  ext d
  simp only [mem_filter, Nat.mem_divisors, mem_image]
  constructor
  · rintro ⟨⟨hd, _⟩, ⟨k, rfl⟩⟩
    exact ⟨k, ⟨(Nat.mul_dvd_mul_iff_left hr).mp hd, ht.ne'⟩, rfl⟩
  · rintro ⟨k, ⟨hk, _⟩, rfl⟩
    exact ⟨⟨(Nat.mul_dvd_mul_iff_left hr).mpr hk, (Nat.mul_pos hr ht).ne'⟩, dvd_mul_right r k⟩

theorem moebius_upper_divisor_sum {r n : ℕ} (hn : Squarefree n) (hrn : r ∣ n) :
    (∑ d ∈ n.divisors, if r ∣ d then (ArithmeticFunction.moebius d : ℝ) else 0) =
      if r = n then (ArithmeticFunction.moebius r : ℝ) else 0 := by
  obtain ⟨t, rfl⟩ := hrn
  have hr : 0 < r := Nat.pos_of_ne_zero (left_ne_zero_of_mul hn.ne_zero)
  have ht : 0 < t := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.ne_zero)
  have hcop := Nat.coprime_of_squarefree_mul hn
  rw [← sum_filter, divisors_multiple_image hr ht,
    sum_image (fun _ _ _ _ h => Nat.mul_left_cancel hr h)]
  have hm : (∑ k ∈ t.divisors, (ArithmeticFunction.moebius (r * k) : ℝ)) =
      (ArithmeticFunction.moebius r : ℝ) * ∑ k ∈ t.divisors, (ArithmeticFunction.moebius k : ℝ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (hcop.coprime_dvd_right (Nat.mem_divisors.mp hk).1)
    exact_mod_cast h
  rw [hm, moebius_divisor_sum]
  by_cases ht1 : t = 1
  · simp [ht1]
  · have hne : r ≠ r * t := by
      intro h
      exact ht1 ((Nat.mul_eq_left hr.ne').mp h.symm)
    simp [ht1, hne]

theorem restricted_moebius_upper_sum {D : Finset ℕ} (hD : DivisorClosed D)
    {n : ℕ} (hn : n ∈ D) (hsq : Squarefree n) (r : ℕ) :
    (∑ d ∈ D, if r ∣ d ∧ d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0) =
      if r = n then (ArithmeticFunction.moebius r : ℝ) else 0 := by
  have he : (∑ d ∈ D, if r ∣ d ∧ d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0) =
      ∑ d ∈ n.divisors, if r ∣ d then (ArithmeticFunction.moebius d : ℝ) else 0 := by
    rw [← sum_dvd_eq_divisor_sum hD hn hsq.ne_zero]
    apply sum_congr rfl
    intro d _
    by_cases hrd : r ∣ d <;> by_cases hdn : d ∣ n <;> simp [hrd, hdn]
  rw [he]
  by_cases hrn : r ∣ n
  · exact moebius_upper_divisor_sum hsq hrn
  · have hne : r ≠ n := by rintro rfl; exact hrn dvd_rfl
    rw [if_neg hne]
    apply sum_eq_zero
    intro d hd
    have hnot : ¬r ∣ d := fun h => hrn (h.trans (Nat.mem_divisors.mp hd).1)
    simp [hnot]

/-- The precise missing bridge from explicit divisor-sum weights to diagonal minimizers. -/
theorem selbergWeight_transform {D : Finset ℕ} (hD : DivisorClosed D)
    (hsq : ∀ n ∈ D, Squarefree n) {r : ℕ} (hr : r ∈ D) :
    divisorTransform D (selbergWeight D) r =
      (ArithmeticFunction.moebius r : ℝ) / ((r.totient : ℝ) * selbergJ D) := by
  unfold divisorTransform
  have ht : ∀ d ∈ D,
      (if r ∣ d then selbergWeight D d / d else 0) =
      ∑ n ∈ D, if r ∣ d ∧ d ∣ n then
        (ArithmeticFunction.moebius d : ℝ) / (selbergJ D * n.totient) else 0 := by
    intro d hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (hsq d hd).ne_zero
    by_cases hrd : r ∣ d
    · simp only [hrd, if_true, true_and, selbergWeight]
      rw [mul_sum, sum_div]
      apply sum_congr rfl
      intro n _
      by_cases hdn : d ∣ n <;> simp [hdn]
      calc
        _ = ((ArithmeticFunction.moebius d : ℝ) / (selbergJ D * n.totient)) * ((d : ℝ) / d) := by ring
        _ = _ := by rw [div_self hd0, mul_one]
    · simp [hrd]
  rw [sum_congr rfl ht, sum_comm]
  have hu : ∀ n ∈ D,
      (∑ d ∈ D, if r ∣ d ∧ d ∣ n then
        (ArithmeticFunction.moebius d : ℝ) / (selbergJ D * n.totient) else 0) =
      (if r = n then (ArithmeticFunction.moebius r : ℝ) else 0) /
        (selbergJ D * n.totient) := by
    intro n hn
    rw [← restricted_moebius_upper_sum hD hn (hsq n hn) r, sum_div]
    apply sum_congr rfl
    intro d _
    split_ifs <;> simp
  rw [sum_congr rfl hu]
  simp only [ite_div, zero_div]
  simp [hr, mul_comm]

theorem selbergWeight_energy {D : Finset ℕ} (hD : DivisorClosed D) (h1 : 1 ∈ D)
    (hsq : ∀ n ∈ D, Squarefree n) : selbergEnergy D (selbergWeight D) = 1 / selbergJ D := by
  apply selbergEnergy_eq_of_transform hD (fun d hd => (hsq d hd).ne_zero) h1
    (selbergWeight_one h1 hsq)
  exact fun r hr => selbergWeight_transform hD hsq hr

/-- General optimized Selberg–DIT transfer from a proved discrepancy estimate. -/
theorem optimized_wheeled_selberg_bound_of_error {Q : ℕ} {ρ : ℝ}
    (herror : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |intervalError Q a b| ≤ ρ)
    {D : Finset ℕ} (hD : DivisorClosed D) (h1 : 1 ∈ D)
    (hsq : ∀ d ∈ D, Squarefree d) (hcop : ∀ d ∈ D, d.Coprime Q)
    {α β : ℝ} (hα : 0 ≤ α) (hab : α ≤ β) :
    ((siftedSet (wheelInterval Q α β) D).card : ℝ) ≤
      density Q * (β - α) / selbergJ D + ρ * (sieveUpsilon D / selbergJ D) ^ 2 := by
  have h := wheeled_selberg_bound_of_error herror h1
    (fun d hd => Nat.pos_of_ne_zero (hsq d hd).ne_zero) hcop (selbergWeight_one h1 hsq) hα hab
  rw [selbergWeight_energy hD h1 hsq, selbergWeight_L1 hD h1 hsq] at h
  simpa only [mul_one_div] using h

/-- Optimized single-board Selberg–DIT bound for every positive divisor of 210. -/
theorem optimized_wheeled_selberg_bound {Q : ℕ} (hQ : 0 < Q) (hdiv : Q ∣ 210)
    {D : Finset ℕ} (hD : DivisorClosed D) (h1 : 1 ∈ D)
    (hsq : ∀ d ∈ D, Squarefree d) (hcop : ∀ d ∈ D, d.Coprime Q)
    {α β : ℝ} (hα : 0 ≤ α) (hab : α ≤ β) :
    ((siftedSet (wheelInterval Q α β) D).card : ℝ) ≤
      density Q * (β - α) / selbergJ D +
        (106 : ℝ) / 35 * (sieveUpsilon D / selbergJ D) ^ 2 := by
  have h := wheeled_selberg_bound hQ hdiv h1
    (fun d hd => Nat.pos_of_ne_zero (hsq d hd).ne_zero) hcop (selbergWeight_one h1 hsq) hα hab
  rw [selbergWeight_energy hD h1 hsq, selbergWeight_L1 hD h1 hsq] at h
  simpa only [mul_one_div] using h

/-- The manuscript's central wheel-210 Selberg–DIT inequality at an integer sieve level. -/
theorem optimized_wheel210_bound {W : ℕ} (hW : 1 ≤ W) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((siftedSet (wheelInterval 210 x (x + y)) (sieveSupport 210 W)).card : ℝ) ≤
      (8 : ℝ) / 35 * y / selbergJ (sieveSupport 210 W) +
        (106 : ℝ) / 35 *
          (sieveUpsilon (sieveSupport 210 W) / selbergJ (sieveSupport 210 W)) ^ 2 := by
  have h := optimized_wheeled_selberg_bound (by norm_num : 0 < 210) (dvd_refl 210)
    (sieveSupport_divisorClosed 210 W) (sieveSupport_one hW)
    (fun d hd => (mem_sieveSupport.mp hd).2.1) (fun d hd => (mem_sieveSupport.mp hd).2.2)
    hx (by linarith : x ≤ x + y)
  simpa only [density_210, add_sub_cancel_left] using h

end BrunTitchmarsh

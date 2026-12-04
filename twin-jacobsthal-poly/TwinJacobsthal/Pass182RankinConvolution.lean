import TwinJacobsthal.Pass182RankinCofactorSum

namespace TwinJacobsthal.Pass182
open scoped BigOperators

noncomputable def rankinEulerPrimes (W : ℕ) : Finset ℕ := (Finset.Icc 5 W).filter Nat.Prime

noncomputable def rankinEulerWeight (k p : ℕ) : ℝ :=
  (1+2/((p:ℝ)-2))^k-1

noncomputable def rankinEulerMajorant (W k : ℕ) : ℝ :=
  ∏ p ∈ rankinEulerPrimes W, (1+rankinEulerWeight k p/(p:ℝ))

theorem rankin_euler_weight_nonneg {k p : ℕ} (hp : 5 ≤ p) :
    0 ≤ rankinEulerWeight k p := by
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
  have h : (1:ℝ) ≤ 1+2/((p:ℝ)-2) :=
    le_add_of_nonneg_right (div_nonneg (by norm_num) (by linarith))
  unfold rankinEulerWeight
  exact sub_nonneg.mpr (one_le_pow₀ h)

private theorem rankin_euler_product_expand (W k : ℕ) :
    rankinEulerMajorant W k =
      ∑ d ∈ (rankinEulerPrimes W).powerset,
        (∏ p ∈ d, rankinEulerWeight k p)/((∏ p ∈ d, p : ℕ):ℝ) := by
  rw [rankinEulerMajorant, Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro d _
  rw [Nat.cast_prod,Finset.prod_div_distrib]

private theorem rankin_prime_subsets_dvd {n W : ℕ} (hn : 0 < n) (hnW : n ≤ W) :
    ((rankinEulerPrimes W).powerset.filter fun d => (∏ p ∈ d,p) ∣ n) =
      (n.primeFactors.filter (5 ≤ ·)).powerset := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hd, hdvd⟩ p hp
    obtain ⟨hpW,hp'⟩ := Finset.mem_filter.mp (hd hp)
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp', (Finset.dvd_prod_of_mem id hp).trans hdvd,hn.ne'⟩, (Finset.mem_Icc.mp hpW).1⟩
  · intro hd
    refine ⟨?_, (Finset.prod_dvd_prod_of_subset d n.primeFactors id
      (hd.trans (Finset.filter_subset _ _))).trans (Nat.prod_primeFactors_dvd n)⟩
    intro p hp
    obtain ⟨hpN,hp₅⟩ := Finset.mem_filter.mp (hd hp)
    obtain ⟨hp',hdvd,_⟩ := Nat.mem_primeFactors.mp hpN
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp₅,(Nat.le_of_dvd hn hdvd).trans hnW⟩,hp'⟩

private theorem rankin_deletion_expand {n W : ℕ} (hn : 0 < n) (hnW : n ≤ W) (k : ℕ) :
    (rankinDeletionFactor n:ℝ)^k =
      ∑ d ∈ (rankinEulerPrimes W).powerset.filter (fun d => (∏ p ∈ d, p) ∣ n),
        ∏ p ∈ d, rankinEulerWeight k p := by
  rw [rankin_prime_subsets_dvd hn hnW, ← Finset.prod_one_add]
  unfold rankinDeletionFactor
  push_cast
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p _
  unfold rankinEulerWeight
  ring

/-- Finite divisor convolution for the deletion factors. -/
theorem rankin_deletion_convolution {W : ℕ} (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ W) (k : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ S, (rankinDeletionFactor n:ℝ)^k*f n) =
      ∑ d ∈ (rankinEulerPrimes W).powerset, (∏ p ∈ d, rankinEulerWeight k p) *
        ∑ n ∈ S.filter (fun n => (∏ p ∈ d,p) ∣ n), f n := by
  classical
  let P := (rankinEulerPrimes W).powerset
  let h (d : Finset ℕ) := ∏ p ∈ d, rankinEulerWeight k p
  let D (d : Finset ℕ) := ∏ p ∈ d, p
  calc
    _ = ∑ n ∈ S, ∑ d ∈ P.filter (fun d => D d ∣ n), h d * f n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [rankin_deletion_expand (hS n hn).1 (hS n hn).2, Finset.sum_mul]
    _ = ∑ d ∈ P, ∑ n ∈ S, if D d ∣ n then h d*f n else 0 := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum,Finset.sum_filter]

private theorem rankin_prime_subset_pos {W : ℕ} {d : Finset ℕ}
    (hd : d ∈ (rankinEulerPrimes W).powerset) : 0 < ∏ p ∈ d,p :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hd hp)).2.pos

private theorem rankin_prime_subset_weight_nonneg {W k : ℕ} {d : Finset ℕ}
    (hd : d ∈ (rankinEulerPrimes W).powerset) : 0 ≤ ∏ p ∈ d,rankinEulerWeight k p :=
  Finset.prod_nonneg fun _ hp => rankin_euler_weight_nonneg
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp hd hp)).1).1

private theorem quotient_injective {d : ℕ} : Set.InjOn (fun n : ℕ => n/d) {n | d ∣ n} := by
  intro a ha b hb h
  exact (Nat.mul_div_cancel' ha).symm.trans
    ((congrArg (fun n => d*n) h).trans (Nat.mul_div_cancel' hb))

/-- A single finite Euler product bounds each deletion moment. -/
theorem rankin_deletion_moment_le (W k : ℕ) :
    (∑ n ∈ Finset.Icc 1 W, (rankinDeletionFactor n:ℝ)^k) ≤
      (W:ℝ)*rankinEulerMajorant W k := by
  have hS (n : ℕ) (hn : n ∈ Finset.Icc 1 W) : 0 < n ∧ n ≤ W := Finset.mem_Icc.mp hn
  have h := rankin_deletion_convolution (Finset.Icc 1 W) hS k (fun _ => 1)
  simp only [mul_one,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  rw [h,rankin_euler_product_expand,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  let D := ∏ p ∈ d,p
  let T := (Finset.Icc 1 W).filter fun n => D ∣ n
  have hD : 0 < D := rankin_prime_subset_pos hd
  have ht : T.card ≤ W/D := by
    have hcard : T.card ≤ (Finset.Icc 1 (W/D)).card := by
      apply Finset.card_le_card_of_injOn (fun n => n/D)
      · intro n hn
        obtain ⟨hn₀,hnd⟩ := Finset.mem_filter.mp hn
        have hdiv : 1 ≤ n/D := (Nat.le_div_iff_mul_le hD).mpr
          (by simpa using Nat.le_of_dvd (hS n hn₀).1 hnd)
        exact Finset.mem_Icc.mpr ⟨hdiv,Nat.div_le_div_right (hS n hn₀).2⟩
      · exact quotient_injective.mono fun _ hn => (Finset.mem_filter.mp hn).2
    simpa using hcard
  have ht' : (T.card:ℝ) ≤ (W:ℝ)/(D:ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast hD)).mpr
    exact_mod_cast (Nat.mul_le_mul_right D ht).trans (Nat.div_mul_le_self ..)
  have hh := mul_le_mul_of_nonneg_left ht' (rankin_prime_subset_weight_nonneg (k:=k) hd)
  convert hh using 1
  ring

/-- The same Euler product controls the harmonic convolution on both the
full domain and the odd cofactor domain. -/
theorem rankin_deletion_harmonic_le (W g : ℕ) :
    rankinDeletionHarmonic (rankinCofactorDomain W g) ≤
      rankinEulerMajorant W 1 * ∑ n ∈ rankinCofactorDomain W g, 1/(n:ℝ) := by
  let S := rankinCofactorDomain W g
  have hS (n : ℕ) (hn : n ∈ S) : 0 < n ∧ n ≤ W :=
    ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1,
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2.trans (Nat.div_le_self ..)⟩
  have h := rankin_deletion_convolution S hS 1 (fun n => 1/(n:ℝ))
  simp only [pow_one,mul_one_div] at h
  change (∑ a ∈ S, (rankinDeletionFactor a:ℝ)/(a:ℝ)) ≤ _
  rw [h,rankin_euler_product_expand,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d hd
  let D := ∏ p ∈ d,p
  let T := S.filter fun n => D ∣ n
  have hD : 0 < D := rankin_prime_subset_pos hd
  have hsub : T.image (fun n => n/D) ⊆ S := by
    intro q hq
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hns,hnd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnI,hParity⟩ := Finset.mem_filter.mp hns
    have h₁ : 1 ≤ n/D := (Nat.le_div_iff_mul_le hD).mpr
      (by simpa using Nat.le_of_dvd (hS n hns).1 hnd)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨h₁,(Nat.div_le_self ..).trans (Finset.mem_Icc.mp hnI).2⟩,?_⟩
    refine hParity.imp_right ?_
    intro hnOdd
    have hh := (Nat.odd_mul.mp (show Odd (D*(n/D)) from
      (Nat.mul_div_cancel' hnd).symm ▸ Nat.odd_iff.mpr hnOdd)).2
    exact Nat.odd_iff.mp hh
  have hT : (∑ n ∈ T, 1/(n:ℝ)) ≤ (1/(D:ℝ))*∑ n ∈ S, 1/(n:ℝ) := by
    calc
      _ = (1/(D:ℝ))*∑ n ∈ T.image (fun n => n/D), 1/(n:ℝ) := by
        have hinj : ∀ n ∈ T, ∀ m ∈ T, n/D = m/D → n = m := fun n hn m hm h =>
          quotient_injective (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hm).2 h
        rw [Finset.sum_image hinj, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        have hh := Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
        have hh' : (D:ℝ)*((n/D:ℕ):ℝ) = n := by exact_mod_cast hh
        rw [one_div_mul_one_div,hh']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by positivity)
  have hh := mul_le_mul_of_nonneg_left hT (rankin_prime_subset_weight_nonneg (k:=1) hd)
  convert hh using 1 <;> ring

end TwinJacobsthal.Pass182

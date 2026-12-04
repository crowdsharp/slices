import Subcubic.SelbergOptimality
import Oppermann.SieveCutoff

/-! Exact finite square expansion and the Selberg sieve upper bound. -/
namespace Subcubic
open scoped BigOperators
open Oppermann

noncomputable def selbergDivisorWeightSum (W : ℝ) (w : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∑ d ∈ (oddRadicals W).filter (fun d => d ∣ a), w d

theorem selbergDivisorWeightSum_sifted {W z : ℝ} (hW : 1 ≤ W) (hWz : W < z)
    {w : ℕ → ℝ} (hw : w 1 = 1) {a : ℕ} (ha : Sifted z a) :
    selbergDivisorWeightSum W w a = 1 := by
  have hW0 : 0 ≤ W := by linarith
  have h1 : 1 ∈ oddRadicals W := (mem_oddRadicals hW0).mpr
    ⟨by norm_num,by simpa using hW,by decide,by norm_num⟩
  have heq : (oddRadicals W).filter (fun d => d ∣ a) = {1} := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨hd,hda⟩
      obtain ⟨hd0,hdW,_,_⟩ := (mem_oddRadicals hW0).mp hd
      by_contra hd1
      obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd1
      have hpdR : (p:ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd hd0 hpd
      exact ha p hp (lt_of_le_of_lt (hpdR.trans hdW) hWz) (hpd.trans hda)
    · intro hd
      subst d
      exact ⟨h1,Nat.one_dvd a⟩
  simp [selbergDivisorWeightSum,heq,hw]

theorem selberg_sifted_card_le_square_sum {W z : ℝ} (hW : 1 ≤ W) (hWz : W < z)
    (A : Finset ℕ) {w : ℕ → ℝ} (hw : w 1 = 1) :
    ((siftedSet A z).card:ℝ) ≤ ∑ a ∈ A, (selbergDivisorWeightSum W w a)^2 := by
  classical
  calc
    ((siftedSet A z).card:ℝ) = ∑ a ∈ siftedSet A z, (selbergDivisorWeightSum W w a)^2 := by
      have h : ∀ a ∈ siftedSet A z, (selbergDivisorWeightSum W w a)^2 = (1:ℝ) := by
        intro a ha
        rw [selbergDivisorWeightSum_sifted hW hWz hw (Finset.mem_filter.mp ha).2]
        norm_num
      simp only [Finset.sum_congr rfl h,Finset.sum_const, nsmul_eq_mul,mul_one]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun a _ _ => sq_nonneg _)

theorem selberg_sieve_square_expansion (W : ℝ) (w : ℕ → ℝ) (A : Finset ℕ) :
    (∑ a ∈ A, (selbergDivisorWeightSum W w a)^2) =
      ∑ d ∈ oddRadicals W, ∑ e ∈ oddRadicals W,
        w d*w e*((divisibleSet A (d.lcm e)).card:ℝ) := by
  classical
  simp only [selbergDivisorWeightSum,pow_two,Finset.sum_filter,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  calc
    (∑ a ∈ A, (if e ∣ a then w e else 0)*(if d ∣ a then w d else 0)) =
        ∑ a ∈ A.filter (fun a => d.lcm e ∣ a), w d*w e := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a ha
      simp only [Nat.lcm_dvd_iff]
      by_cases hd : d ∣ a <;> by_cases he : e ∣ a <;> simp [hd,he,mul_comm]
    _ = _ := by simp [divisibleSet,Finset.sum_const,nsmul_eq_mul]; ring

theorem selberg_remainder_term_le (u v r : ℝ) (hr : |r| ≤ 1) : u*v*r ≤ |u| * |v| := by
  calc
    u*v*r ≤ |u*v*r| := le_abs_self _
    _ = |u| * |v| * |r| := by simp only [abs_mul]
    _ ≤ |u| * |v| * 1 := mul_le_mul_of_nonneg_left hr (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := mul_one _

theorem selberg_square_sum_upper (W H : ℝ) (w : ℕ → ℝ) (A : Finset ℕ)
    (hr : ∀ d ∈ oddRadicals W, ∀ e ∈ oddRadicals W,
      |((divisibleSet A (d.lcm e)).card:ℝ)-H/(d.lcm e:ℝ)| ≤ 1) :
    (∑ a ∈ A, (selbergDivisorWeightSum W w a)^2) ≤
      H*oddSelbergQuadratic W w+(∑ d ∈ oddRadicals W, |w d|)^2 := by
  rw [selberg_sieve_square_expansion]
  unfold oddSelbergQuadratic
  simp only [pow_two,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  apply Finset.sum_le_sum
  intro e he
  have h := selberg_remainder_term_le (w d) (w e)
    (((divisibleSet A (d.lcm e)).card:ℝ)-H/(d.lcm e:ℝ)) (hr d hd e he)
  simp only [div_eq_mul_inv] at h ⊢
  nlinarith

theorem selberg_sieve_upper {W z H : ℝ} (hW : 1 ≤ W) (hWz : W < z)
    (A : Finset ℕ)
    (hr : ∀ d ∈ oddRadicals W, ∀ e ∈ oddRadicals W,
      |((divisibleSet A (d.lcm e)).card:ℝ)-H/(d.lcm e:ℝ)| ≤ 1) :
    ((siftedSet A z).card:ℝ) ≤ H/oddSelbergDenominator W+
      (∑ d ∈ oddRadicals W, |oddSelbergWeight W d|)^2 := by
  apply (selberg_sifted_card_le_square_sum hW hWz A (oddSelbergWeight_one hW)).trans
  have h := selberg_square_sum_upper W H (oddSelbergWeight W) A hr
  rw [oddSelbergWeight_quadratic hW] at h
  simpa only [div_eq_mul_inv,mul_one,one_mul] using h

end Subcubic

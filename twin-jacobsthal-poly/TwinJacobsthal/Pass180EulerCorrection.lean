import TwinJacobsthal.Pass180EulerPage0
import TwinJacobsthal.Pass180EulerPage1
import TwinJacobsthal.Pass180EulerPage2
import TwinJacobsthal.Pass180EulerPage3
import TwinJacobsthal.Pass180EulerPage4
import TwinJacobsthal.Pass180EulerPage5
import TwinJacobsthal.Pass180EulerPage6
import TwinJacobsthal.Pass180EulerPage7

open scoped BigOperators
namespace TwinJacobsthal.Pass180

theorem rankin_euler_head : eulerHeadPartial 10000 ≤ (821278269 / 10^9 : ℝ) := by
  have h₀ : eulerHeadPartial 0 = 0 := by simp [eulerHeadPartial]
  linarith only [h₀, eulerHeadThrough4, eulerHeadThrough9, eulerHeadThrough14,
    eulerHeadThrough19, eulerHeadThrough24, eulerHeadThrough29, eulerHeadThrough34, eulerHeadThrough39]

theorem rankin_euler_tail (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hlo : ∀ p ∈ S, 10000 ≤ p) :
    (∑ p ∈ S, eulerExcess (eulerRatio p)) ≤ (401 / 798 : ℝ) * (3 / (2 * 21)) := by
  let f : ℕ → ℕ := fun j => 2 * j + 10001
  have hf : Function.Injective f := by
    intro j k h
    dsimp [f] at h
    omega
  let T := (Finset.range (S.sup id + 1)).image f
  have hST : S ⊆ T := by
    intro p hp
    have hodd := (hS p hp).eq_two_or_odd.resolve_left (by have := hlo p hp; omega)
    have hp₀ := hlo p hp
    have hp₁ : p ≤ S.sup id := Finset.le_sup (f := id) hp
    refine Finset.mem_image.mpr ⟨(p - 10001) / 2, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp [f]
    omega
  calc
    (∑ p ∈ S, eulerExcess (eulerRatio p)) ≤
        ∑ p ∈ S, (401 / 798 : ℝ) * (p : ℝ) ^ (-(4 / 3) : ℝ) :=
      Finset.sum_le_sum fun p hp => euler_excess_tail (hlo p hp)
    _ ≤ ∑ p ∈ T, (401 / 798 : ℝ) * (p : ℝ) ^ (-(4 / 3) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hST fun p _ _ => by positivity
    _ = (401 / 798 : ℝ) *
        (∑ j ∈ Finset.range (S.sup id + 1), (2 * (j : ℝ) + 10001) ^ (-(4 / 3) : ℝ)) := by
      rw [Finset.mul_sum]
      unfold T
      rw [Finset.sum_image (fun _ _ _ _ h => hf h)]
      simp [f, Nat.cast_add, Nat.cast_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (odd_euler_tail _) (by norm_num)

theorem rankin_euler_two_thirds (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∑ p ∈ S, eulerExcess (eulerRatio p)) ≤ (429 / 500 : ℝ) := by
  have hhead : (∑ p ∈ S.filter (· < 10000), eulerExcess (eulerRatio p)) ≤ eulerHeadPartial 10000 := by
    unfold eulerHeadPartial
    calc
      _ = ∑ p ∈ S.filter (· < 10000), eulerPrimeTerm p := by
        apply Finset.sum_congr rfl
        intro p hp
        simp [eulerPrimeTerm, hS p (Finset.mem_filter.mp hp).1]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
        (fun p _ _ => euler_prime_term_nonneg p)
  have htail := rankin_euler_tail (S.filter (¬ · < 10000))
    (fun p hp => hS p (Finset.mem_filter.mp hp).1)
    (fun p hp => le_of_not_gt (Finset.mem_filter.mp hp).2)
  rw [← Finset.sum_filter_add_sum_filter_not S (· < 10000)]
  have hh := hhead.trans rankin_euler_head
  linarith only [hh, htail]

theorem euler_excess_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    eulerExcess x ≤ eulerExcess y := by
  have hx₁ : 0 < 1 - x := sub_pos.mpr (hxy.trans_lt hy)
  have hy₁ : 0 < 1 - y := sub_pos.mpr hy
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy₁ hx₁)
  rw [Real.log_div hy₁.ne' hx₁.ne'] at hlog
  have hr : (1 - y) / (1 - x) - 1 ≤ x - y := by
    rw [sub_le_iff_le_add, div_le_iff₀ hx₁]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr hxy)]
  unfold eulerExcess
  linarith only [hlog, hr]

noncomputable def rankinEulerCorrection (S : Finset ℕ) (s : ℝ) : ℝ :=
  ∑ p ∈ S, eulerExcess ((p : ℝ) ^ (-s))

/-- Uniform in the finite prime set and in the Rankin exponent (s \ge 2/3). -/
theorem rankin_euler_correction_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {s : ℝ} (hs : 2 / 3 ≤ s) : rankinEulerCorrection S s ≤ (429 / 500 : ℝ) := by
  apply le_trans _ (rankin_euler_two_thirds S hS)
  apply Finset.sum_le_sum
  intro p hp
  have hp' := hS p hp
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.one_lt.le
  exact euler_excess_mono (by positivity) (Real.rpow_le_rpow_of_exponent_le hpR (neg_le_neg hs))
    (euler_ratio_lt_one hp'.one_lt)

theorem rankin_euler_manuscript_bound (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {s : ℝ} (hs : 2 / 3 ≤ s) :
    rankinEulerCorrection S s ≤ (8653 / 10000 : ℝ) :=
  (rankin_euler_correction_le S hS hs).trans (by norm_num)

end TwinJacobsthal.Pass180

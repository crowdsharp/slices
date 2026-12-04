import Goldbach.V61RichertSharedPrimeDiscount

/-! The remaining common-prime charge after accounting for its Richert weights. -/
open scoped BigOperators
open Classical
namespace Goldbach.SelbergCounting

noncomputable section

def commonResidualWeight (A K : ℝ) (q : ℕ) : ℝ :=
  max 0 (1-2*richertWeight A q/K)

theorem commonResidualWeight_nonneg (A K : ℝ) (q : ℕ) :
    0 ≤ commonResidualWeight A K q := le_max_left _ _

theorem commonResidualWeight_le_one (A : ℝ) {K : ℝ} (hK : 0 < K) (q : ℕ) :
    commonResidualWeight A K q ≤ 1 := max_le (by norm_num)
      (sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) (richertWeight_nonneg A q)) hK.le))

theorem product_deleted_joint_common_residual {ι : Type*} (S : Finset ι) (a b : ι → ℕ)
    (Q C : Finset ℕ) (sq : ι → ℝ) (R ra rb : ℕ) (A K : ℝ) (hK : 0 < K)
    (ha : ∀ i ∈ S, a i ≠ 0) (hb : ∀ i ∈ S, b i ≠ 0)
    (hcommon : ∀ i ∈ S, ∀ q ∈ C, q.Prime ∧ (q ∣ a i → q ∣ b i))
    (hlocal : ∀ i ∈ S, productSquarePenalty Q (a i) (b i) =
      sq i+∑ q ∈ C, if q ∣ a i then (1 : ℝ) else 0)
    (hcover : ∀ i ∈ S, ∀ q, q.Prime → q^2 ∣ a i*b i → q ∈ Q)
    (ht : ∀ i ∈ S, K ≤ ((R : ℝ)+1)-(Real.log (a i)+Real.log (b i))/A)
    (hl : ∀ i ∈ S, K ≤ ((ra : ℝ)+1)-Real.log (a i)/A)
    (hr : ∀ i ∈ S, K ≤ ((rb : ℝ)+1)-Real.log (b i)/A) :
    (∑ i ∈ S, (1-(richert A (a i)+richert A (b i))/K-sq i-
      (∑ q ∈ C, if q ∣ a i then commonResidualWeight A K q else 0))) ≤
      ((S.filter (fun i => cleanJoint (a i) (b i) R ra rb)).card : ℝ) := by
  refine le_trans ?_ (product_deleted_joint_without_common S a b Q R ra rb A K hK hcover ht hl hr)
  apply Finset.sum_le_sum
  intro i hi
  have hW := div_le_div_of_nonneg_right
    (richertWithoutCommon_le_sub_window A C (ha i hi) (hb i hi) (hcommon i hi)) hK.le
  have h := Finset.sum_le_sum (s := C) (f := fun q => if q∣a i then 1-2*richertWeight A q/K else 0)
    (g := fun q => if q∣a i then commonResidualWeight A K q else 0) (fun q _ => by
      dsimp only
      split_ifs <;> [exact le_max_right _ _; exact le_rfl])
  have he :
      (∑ q ∈ C, if q∣a i then 1-2*richertWeight A q/K else 0) =
      (∑ q ∈ C, if q∣a i then (1 : ℝ) else 0)-
      2*(∑ q ∈ C, if q∣a i then richertWeight A q else 0)/K := by
    rw [Finset.mul_sum,Finset.sum_div,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    split_ifs <;> simp
  rw [sub_div] at hW
  rw [he] at h
  rw [hlocal i hi]
  linarith only [hW,h]

theorem commonResidualWeight_div_le_of_tangent {A K x : ℝ} {q : ℕ}
    (hA : 0 < A) (hK : 0 < K) (hx : 0 < x) (hq : 0 < q)
    (hcut : Real.log x-1 ≤ A*(1-K/2)) :
    commonResidualWeight A K q/(q : ℝ) ≤ 2/(K*A*x) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog := Real.log_le_sub_one_of_pos (div_pos hqR hx)
  rw [Real.log_div hqR.ne' hx.ne'] at hlog
  have ha : Real.log (q : ℝ) ≤ A*(1-K/2)+(q : ℝ)/x := by linarith only [hcut,hlog]
  have hA' := (div_le_div_of_nonneg_right ha hA.le)
  rw [add_div, mul_div_cancel_left₀ _ hA.ne'] at hA'
  have hw : 1-Real.log (q : ℝ)/A ≤ richertWeight A q := le_max_right _ _
  have hnum : 1-2*richertWeight A q/K ≤ 2*((q : ℝ)/x/A)/K := by
    have h₁ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA' (by norm_num : (0:ℝ)≤2)) hK.le
    have h₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ)≤2)) hK.le
    have he : (2 : ℝ)*(1-K/2)/K = 2/K-1 := by field_simp [hK.ne']
    have h₃ : (2 : ℝ)*(Real.log (q : ℝ)/A)/K ≤ 2/K-1+2*((q : ℝ)/x/A)/K := by
      calc
        _ ≤ (2 : ℝ)*(1-K/2+(q : ℝ)/x/A)/K := h₁
        _ = _ := by rw [mul_add,add_div,he]
    have h₄ : (2 : ℝ)/K-2*(Real.log (q : ℝ)/A)/K ≤ 2*richertWeight A q/K := by
      simpa only [mul_sub,mul_one,sub_div] using h₂
    linarith only [h₃,h₄]
  have hh : commonResidualWeight A K q ≤ 2*((q : ℝ)/x/A)/K :=
    max_le (by positivity) hnum
  apply (div_le_div_of_nonneg_right hh hqR.le).trans_eq
  field_simp [hK.ne',hA.ne',hx.ne',hqR.ne']
  ring

end
end Goldbach.SelbergCounting
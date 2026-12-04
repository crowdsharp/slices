import TwinJacobsthal.Pass136HighLayers
import TwinJacobsthal.Pass136LinearMoment

namespace TwinJacobsthal.Pass136
open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP Pass103 Pass104 Pass105
noncomputable section
set_option maxHeartbeats 4000000

/-- A separable minorant on the square of primes below q^(X/2).
The diagonal is subtracted before dividing the ordered sum by two. -/
theorem pair_gain_high {q : ℕ} (hq : Real.exp 600000+1 ≤ (q:ℝ)) {X b : ℝ}
    (hX : 2 ≤ X) (hXt : X ≤ 51/20) (hb : 0 ≤ b) (hbm : b ≤ halfMoment q (X/2)) :
    (315/1000)*b^2-3/10^6 ≤ pairLayer q ((q:ℝ)^X) := by
  let R := (q:ℝ)^(X/2)
  let W := (q:ℝ)^X
  let A := primeJWindow q R
  let B := primeJWindow q W
  let f := halfWeight q (X/2)
  let w := fun p => jWeight p*f p
  let c := coefficient-18/10^6
  let F := fun ds : Finset ℕ => (∏ p ∈ ds,jWeight p)*(sieveV q*J0Inclusive (W/(primeProduct ds:ℝ)))
  have hq1 : 1 < (q:ℝ) := by linarith [Real.add_one_le_exp (600000:ℝ)]
  have hq0 : 0 < (q:ℝ) := by linarith
  have hqbig := Pass127.high_cutoff_size hq
  have hR : 0 < R := Real.rpow_pos_of_pos hq0 _
  have hW : 0 < W := Real.rpow_pos_of_pos hq0 _
  have hRW : R ≤ W := Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
  have hqR : (q:ℝ) ≤ R := by
    simpa only [R,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq1.le (show 1 ≤ X/2 by linarith)
  have hAB : A ⊆ B := by
    intro p hp
    obtain ⟨hpr,hpq,hpR⟩ := (mem_primeJWindow hR.le).mp hp
    exact (mem_primeJWindow hW.le).mpr ⟨hpr,hpq,hpR.trans hRW⟩
  have hj : ∀ p ∈ B, 0 ≤ jWeight p := by
    intro p hp
    have hm := (mem_primeJWindow hW.le).mp hp
    exact jWeight_nonneg (by exact_mod_cast (show (3:ℝ) ≤ p by linarith [hm.2.1]))
  have hf : ∀ p ∈ A, 0 ≤ f p ∧ f p ≤ 1 := by
    intro p hp
    have hm := (mem_primeJWindow hR.le).mp hp
    have hp0 : 0 < (p:ℝ) := hq0.trans_le hm.2.1
    unfold f halfWeight
    refine ⟨div_nonneg (sub_nonneg.mpr (Real.log_le_log hp0 hm.2.2)) (Real.log_pos hq1).le,?_⟩
    apply (div_le_iff₀ (Real.log_pos hq1)).mpr
    rw [Real.log_rpow hq0]
    have hl := Real.log_le_log hq0 hm.2.1
    nlinarith only [hl,mul_le_mul_of_nonneg_right (show X/2 ≤ 2 by linarith) (Real.log_pos hq1).le]
  have hc₁ : (315/1000:ℝ) ≤ 2*c := by unfold c coefficient; linarith only [initial_coefficient.1]
  have hc₂ : 2*c ≤ 1 := by unfold c coefficient; linarith only [initial_coefficient.2]
  have hc : 0 ≤ c := by dsimp [c] at hc₁ ⊢; linarith only [hc₁]
  have hF : ∀ ds ∈ B.powersetCard 2, 0 ≤ F ds := by
    intro ds hd
    exact mul_nonneg (Finset.prod_nonneg (fun p hp => hj p ((Finset.mem_powersetCard.mp hd).1 hp)))
      (mul_nonneg (sieveV_pos q).le (J0Inclusive_nonneg _))
  have hpair : (∑ ds ∈ A.powersetCard 2,F ds) ≤ pairLayer q W := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun ds hd _ => hF ds hd)
    intro ds hd
    exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp hd).1.trans hAB,(Finset.mem_powersetCard.mp hd).2⟩
  have hpw : ∀ p ∈ A, 0 ≤ w p ∧ w p ≤ 1/10^8 := by
    intro p hp
    have hq' := (mem_primeJWindow hR.le).mp hp
    have hJ : jWeight p ≤ 1/10^8 := by
      unfold jWeight
      exact (div_le_iff₀ (by linarith only [hqbig,hq'.2.1])).mpr (by linarith only [hqbig,hq'.2.1])
    exact ⟨mul_nonneg (hj p (hAB hp)) (hf p hp).1,
      (mul_le_of_le_one_right (hj p (hAB hp)) (hf p hp).2).trans hJ⟩
  have hmass : ∑ p ∈ A,jWeight p ≤ 2 := by
    have h := (abs_le.mp (mass_error_high hq hqR)).2
    rw [jWindowModel,show Real.log R=(X/2)*Real.log q by exact Real.log_rpow hq0 _,
      Real.log_mul (by linarith : X/2≠0) (Real.log_pos hq1).ne'] at h
    have hh := Real.log_le_sub_one_of_pos (show 0 < X/2 by linarith)
    change firstMass A jWeight ≤ _
    linarith only [h,hh,hXt]
  have hsumw : ∑ p ∈ A,w p ≤ 2 :=
    (Finset.sum_le_sum (fun p hp => mul_le_of_le_one_right (hj p (hAB hp)) (hf p hp).2)).trans hmass
  have hdiag : (∑ p ∈ A,(w p)^2) ≤ 2/10^8 := by
    calc
      _ ≤ ∑ p ∈ A,(1/10^8)*w p := Finset.sum_le_sum (fun p hp => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hpw p hp).2 (hpw p hp).1)
      _ ≤ _ := by rw [← Finset.mul_sum]; linarith only [hsumw]
  have hpoint : ∀ p ∈ A, ∀ r ∈ A,
      4*c*(if p≠r then w p*w r else 0)-(1/10^6)*(jWeight p*jWeight r) ≤
        (if p≠r then F {p,r} else 0) := by
    intro p hp r hr
    have hprw := mul_nonneg (hj p (hAB hp)) (hj r (hAB hr))
    by_cases hne : p≠r
    · rw [if_pos hne,if_pos hne]
      have hp' := (mem_primeJWindow hR.le).mp hp
      have hr' := (mem_primeJWindow hR.le).mp hr
      have hp0 : 0 < (p:ℝ) := hq0.trans_le hp'.2.1
      have hr0 : 0 < (r:ℝ) := hq0.trans_le hr'.2.1
      have he : R*R=W := by unfold R W; rw [← Real.rpow_add hq0]; congr 1; ring
      have hh : 1 ≤ W/((p:ℝ)*r) := (one_le_div (mul_pos hp0 hr0)).mpr (he ▸
        mul_le_mul hp'.2.2 hr'.2.2 hr0.le hR.le)
      let Y := f p+f r
      have hY : 0 ≤ Y := add_nonneg (hf p hp).1 (hf r hr).1
      have hlog : Real.log (W/((p:ℝ)*r))=Y*Real.log q := by
        rw [Real.log_div hW.ne' (mul_pos hp0 hr0).ne',Real.log_mul hp0.ne' hr0.ne']
        unfold Y f halfWeight
        rw [← he,Real.log_mul hR.ne' hR.ne']
        field_simp [(Real.log_pos hq1).ne'] <;> ring
      have hJ := (directional_zeroth_high hq hY hh hlog).1
      have hm : 4*f p*f r ≤ Y^2 := by dsimp [Y]; nlinarith only [sq_nonneg (f p-f r)]
      have hl : 4*c*f p*f r-1/10^6 ≤ sieveV q*J0Inclusive (W/((p:ℝ)*r)) := by
        have hh' := mul_le_mul_of_nonneg_left hm hc
        change _ ≤ c*Y^2 at hh'
        dsimp [c] at hh' ⊢
        nlinarith only [hh',hJ]
      simp only [F,primeProduct,Finset.prod_insert (Finset.not_mem_singleton.mpr hne),Finset.prod_singleton,Nat.cast_mul]
      dsimp [w]
      linarith only [mul_le_mul_of_nonneg_left hl hprw]
    · rw [if_neg hne,if_neg hne]
      linarith only [mul_nonneg (by norm_num : (0:ℝ) ≤ 1/10^6) hprw]
  have ht := Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (hpoint p hp))
  rw [← orderedSubsetSum_two,orderedSubsetSum_factorial] at ht
  norm_num only [Nat.factorial,Nat.cast_ofNat,Nat.cast_one,Nat.cast_mul,Nat.reduceMul,mul_one] at ht
  have he : (∑ p ∈ A, ∑ r ∈ A, if p≠r then w p*w r else 0) =
      (∑ p ∈ A,w p)^2-∑ p ∈ A,(w p)^2 := by
    rw [sq,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hr : (∑ r ∈ A, if p≠r then w p*w r else 0) = ∑ r ∈ A.erase p,w p*w r := by
      rw [sum_erase_as_if]
      apply Finset.sum_congr rfl
      intro r _
      by_cases he' : p=r <;> simp [he']
    rw [hr,Finset.mul_sum,← Finset.sum_erase_add _ _ hp]
    ring
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at ht
  rw [he] at ht
  norm_num at ht
  have hmass_product : (∑ p ∈ A, jWeight p*(∑ r ∈ A,jWeight r)) = (∑ p ∈ A,jWeight p)^2 := by
    rw [← Finset.sum_mul,← sq]
  rw [hmass_product] at ht
  have hmass2 := pow_le_pow_left₀ (Finset.sum_nonneg (fun p hp => hj p (hAB hp))) hmass 2
  have hb2 := pow_le_pow_left₀ hb (show b ≤ ∑ p ∈ A,w p from hbm) 2
  have hcd := mul_le_mul hc₂ hdiag (Finset.sum_nonneg (fun p _ => sq_nonneg (w p))) (by norm_num)
  have hbb := mul_le_mul_of_nonneg_right hc₁ (sq_nonneg b)
  have hbb' := mul_le_mul_of_nonneg_left hb2 (mul_nonneg (by norm_num : (0:ℝ)≤2) hc)
  change (315/1000)*b^2-3/10^6 ≤ pairLayer q W
  have hsum : 2*c*(∑ p ∈ A,w p)^2-202/10^8 ≤ ∑ ds ∈ A.powersetCard 2,F ds := by
    linear_combination (1/2:ℝ)*ht+hcd+(1/2000000:ℝ)*hmass2
  exact ((sub_le_sub (hbb.trans hbb') (by norm_num : (202/10^8:ℝ)≤3/10^6)).trans hsum).trans hpair

end
end TwinJacobsthal.Pass136

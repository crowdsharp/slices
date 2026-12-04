import TwinJacobsthal.Pass97Signed

open scoped BigOperators
open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP
namespace TwinJacobsthal.Pass98
noncomputable section

private def bits (n : ℕ) : ℕ :=
  if n < 8 then 3 else if n < 16 then 4 else if n < 32 then 5 else if n < 64 then 6 else if n < 128 then 7 else if n < 256 then 8 else if n < 512 then 9 else if n < 1024 then 10 else n.log2+1

private theorem bits_bound (p : ℕ) : p ≤ 2 ^ bits p := by
  unfold bits
  split_ifs <;> first | exact Nat.lt_log2_self.le | norm_num <;> omega

private def tab : ℕ → ℚ
  | 0 => 0
  | n+1 => tab n + if 5 ≤ n ∧ n.Prime then (2:ℚ)*(bits n)/n else 0

private theorem tab_eq (n : ℕ) : tab n = ∑ p ∈ roughPrimes n, (2:ℚ)*(bits p)/p := by
  simp only [roughPrimes,Finset.sum_filter]
  induction n with
  | zero => simp [tab]
  | succ n ih => rw [tab, Finset.sum_range_succ, ih]

private theorem small_square {B : Finset ℕ} (hB : ∀ p ∈ B, 19 ≤ p ∧ p.Prime) :
    (∑ p ∈ B, (jWeight p)^2) ≤ 23/200 := by
  let C := (roughPrimes 64).filter (19 ≤ ·)
  have hnum : (∑ p ∈ (roughPrimes 64).filter (19 ≤ ·), (2/((p:ℚ)-2))^2) ≤ 49/1000 := by decide +kernel
  have hr := (Rat.cast_le (K:=ℝ)).mpr hnum
  push_cast at hr
  have hsub : B.filter (· < 64) ⊆ C := by
    intro p hp
    obtain ⟨h,h64⟩ := Finset.mem_filter.mp hp
    obtain ⟨h19,hprime⟩ := hB p h
    exact Finset.mem_filter.mpr ⟨mem_roughPrimes.mpr ⟨h64,by omega,hprime⟩,h19⟩
  have hlo := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p => (jWeight p)^2) hsub (fun p _ _ => sq_nonneg _)
  have hhi := square_weight_sum_le (B.filter (fun p => ¬p<64)) 64 (by decide)
    (fun p hp => le_of_not_gt (Finset.mem_filter.mp hp).2)
  rw [← Finset.sum_filter_add_sum_filter_not B (· < 64)]
  dsimp [C,jWeight] at hlo ⊢
  norm_num only [Nat.cast_ofNat] at hhi
  linarith only [hlo, hhi, hr]

private theorem normalized_small {P B : Finset ℕ} (hB : B ⊆ P)
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (h19 : ∀ p ∈ B, 19 ≤ p)
    {W : ℝ} (hW : 0 ≤ W) :
    |normalizedJ (P \ B) W - LogDP.sieveDensity (P \ B)*unrestrictedIE P B jWeight W| ≤ 13/100 := by
  have hp3 : ∀ p ∈ P, 3 ≤ p := fun p hp => by have := (hP p hp).2; omega
  have hPB : ∀ p ∈ P \ B, 3 ≤ p := fun p hp => hp3 p (Finset.mem_sdiff.mp hp).1
  have hD := (LogDP.sieveDensity_pos hPB).le
  have he := sharp_overlap_rational (z:=(19:ℝ)) hB
    (fun p hp => (show 1 ≤ 3 by decide).trans (hp3 p hp))
    (fun p hp => jWeight_nonneg (hp3 p hp)) (by norm_num)
    (fun p hp => by exact_mod_cast h19 p hp) hW le_rfl
    (small_square (fun p hp => ⟨h19 p hp,(hP p (hB hp)).1⟩)) (by norm_num)
  have hs := mul_le_mul_of_nonneg_left he hD
  have hnorm := (normalizedJ_bounds hPB (W/19^2)).2
  unfold normalizedJ at hnorm ⊢
  rw [← mul_sub,abs_mul,abs_of_nonneg hD]
  norm_num only [show (23/200:ℝ)/(1-23/200)=23/177 by norm_num] at hs
  linarith only [hs,hnorm]

theorem overlap19 {q : ℕ} {W : ℝ} (hq : 19 ≤ q)
    (hW : (q:ℝ) ≤ W) (hcut : W ≤ (q:ℝ)^5) :
    let B := roughPrimes (⌊W⌋₊+1) \ roughPrimes q
    |LogDP.normalizedJ (roughPrimes q) W - LogDP.sieveDensity (roughPrimes q) *
      ∑ D ∈ B.powerset.filter (fun D => D.card < 5),
        (-1 : ℝ)^D.card * (∏ p ∈ D, LogDP.jWeight p) * J0Inclusive (W/(primeProduct D : ℝ))|
      ≤ 13/100 := by
  let T := roughPrimes (⌊W⌋₊+1)
  have hnon : 0 ≤ W := (Nat.cast_nonneg _).trans hW
  have hsub : roughPrimes q ⊆ T := by
    intro p hp
    have hm := mem_roughPrimes.mp hp
    apply mem_roughPrimes.mpr
    have hf : q ≤ ⌊W⌋₊ := (Nat.le_floor_iff hnon).mpr hW
    exact ⟨by omega, hm.2⟩
  have hB : ∀ p ∈ T \ roughPrimes q, q ≤ p := by
    intro p hp
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp hp
    have hv := (mem_roughPrimes.mp ht).2
    by_contra! h
    exact hn (mem_roughPrimes.mpr ⟨h,hv⟩)
  have hv : ∀ p ∈ T, p.Prime ∧ 5 ≤ p := fun p hp => ⟨(mem_roughPrimes.mp hp).2.2,(mem_roughPrimes.mp hp).2.1⟩
  have he := normalized_small (P:=T) (B:=T \ roughPrimes q) Finset.sdiff_subset hv
    (fun p hp => hq.trans (hB p hp)) hnon
  rw [unrestrictedIE_eq_signed_J0_of_cover hv Finset.sdiff_subset hnon
      (fun p hp h5 hpW => mem_roughPrimes.mpr ⟨Nat.lt_succ_of_le ((Nat.le_floor_iff hnon).mpr hpW),h5,hp⟩),
    J0Inclusive_weighted_powerset_truncate _ (show (1:ℝ) ≤ q by exact_mod_cast (show 1 ≤ q by omega))
      (fun p hp => by exact_mod_cast hB p hp) (by norm_num : 2 ≤ (5:ℕ)) hcut] at he
  have hdiff : T \ (T \ roughPrimes q) = roughPrimes q := by
    ext p
    simp only [Finset.mem_sdiff]
    constructor
    · tauto
    · intro hp
      exact ⟨hsub hp, fun h => h.2 hp⟩
  rw [hdiff] at he
  exact he


theorem mass19 {q : ℕ} (hq : 19 ≤ q) (hu : q ≤ 31) :
    (∑ p ∈ roughPrimes q, 2*Real.log p/p) ≤ (27/20)*Real.log q := by
  let b : ℕ := 31
  have hsub : roughPrimes q ⊆ roughPrimes b := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_roughPrimes.mp hp
    exact mem_roughPrimes.mpr ⟨lt_of_lt_of_le h hu,h'⟩
  have hmass : (∑ p ∈ roughPrimes b, (2:ℝ)*(bits p)/p) ≤
      (27/5:ℝ) := by
    have hc : tab b ≤ 27/5 := by decide +kernel
    rw [tab_eq] at hc
    have h := (Rat.cast_le (K:=ℝ)).mpr hc
    push_cast at h
    simpa only [Nat.cast_add,Nat.cast_one] using h
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound : (∑ p ∈ roughPrimes q, 2*Real.log p/p) ≤
      (∑ p ∈ roughPrimes b, (2:ℝ)*(bits p)/p)*Real.log 2 := by
    rw [Finset.sum_mul]
    apply le_trans (Finset.sum_le_sum (g:=fun p : ℕ => 2*(bits p)/p*Real.log 2) _)
    · apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p _ _
      positivity
    · intro p hp
      have h5 := (mem_roughPrimes.mp hp).2.1
      have hpos : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
      have hpow : (p:ℝ) ≤ (2:ℝ)^(bits p) := by exact_mod_cast (bits_bound p)
      have hh := Real.log_le_log hpos hpow
      rw [Real.log_pow] at hh
      have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2/(p:ℝ) by positivity)
      convert h using 1 <;> ring
  have hpow : (2:ℝ)^4 ≤ q := by exact_mod_cast (show 2^4 ≤ q by omega)
  have hl := Real.log_le_log (by norm_num) hpow
  rw [Real.log_pow] at hl
  have h := hbound.trans (mul_le_mul_of_nonneg_right hmass hlog.le)
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl,h]


theorem signed_lower_19_31 {q : ℕ} {X : ℝ} (hq : 19 ≤ q) (hsmall : q ≤ 31)
    (hlo : 1 ≤ X) (hhi : X ≤ 5) :
    let W := (q:ℝ)^X
    let B := roughPrimes (⌊W⌋₊+1) \ roughPrimes q
    1-2/X ≤ LogDP.sieveDensity (roughPrimes q) *
      ∑ D ∈ B.powerset.filter (fun D => D.card < 5),
        (-1 : ℝ)^D.card*(∏ p ∈ D, jWeight p)*J0Inclusive (W/(primeProduct D : ℝ)) := by
  dsimp only
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hW : (q:ℝ) ≤ (q:ℝ)^X := by
    simpa using Real.rpow_le_rpow_of_exponent_le hq1 (by linarith : (1:ℝ) ≤ X)
  have hcut : (q:ℝ)^X ≤ (q:ℝ)^5 := by
    simpa only [← Real.rpow_natCast] using (Real.rpow_le_rpow_of_exponent_le hq1 hhi)

  have hq0 : (0:ℝ)<q := by linarith
  have hX : 0<X := by linarith
  have hlog : 0 < Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hprod := mul_pos hX hlog
  have hqR : (19:ℝ) ≤ q := by exact_mod_cast hq
  have hd : 0 < (q:ℝ)-7 := by linarith
  have he := (abs_le.mp (overlap19 hq hW hcut)).2
  have hm := (Pass96.normalizedJ_log_tail (roughPrimes q)
    (fun p hp => by have := (mem_roughPrimes.mp hp).2.1; omega)
    _ (Real.rpow_pos_of_pos hq0 X)).trans (mass19 hq (by omega))
  rw [Real.log_rpow hq0] at hm
  have hh := mul_le_mul_of_nonneg_right he hprod.le
  have hc : (13/100:ℝ)*(X*Real.log q) ≤ (13/20)*Real.log q := by
    linarith only [mul_le_mul_of_nonneg_right hhi hlog.le]
  apply le_of_mul_le_mul_right _ hprod
  have hx : 2/X*(X*Real.log q) = 2*Real.log q := by field_simp; ring
  linarith only [hm,hh,hc,hx]

end
end TwinJacobsthal.Pass98

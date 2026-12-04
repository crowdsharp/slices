import TwinJacobsthal.OptionAGlobalS6
import TwinJacobsthal.Overnight60PureMaxima

namespace TwinJacobsthal.OptionA

open Overnight60 Pass128
open private paired_bound_of_positive_count paired_and_twin_of_bound from TwinJacobsthal.Pass164Applications

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def linearCutoffSix : ℕ := 400000000

private def countScaleSix : ℕ := 2 * 1000000 * 2 ^ 390

def supportConstantSix : ℕ := countScaleSix * linearCutoffSix ^ 6

def pureConstantSix : ℕ := 6 * (supportConstantSix + 1)

private theorem count_scale_six_cast : (countScaleSix:ℝ) = 2 * (rhoCertMinusSix:ℝ) / fCertSix := by
  norm_num [countScaleSix, rhoCertMinusSix, fCertSix]

private theorem count_at_length_six {z : ℝ} (hz : 19 ≤ z) (B : ℕ → Finset ℕ) (L : ℕ)
    (hL : (countScaleSix:ℝ)*z^6 ≤ L)
    (hB : ∀ p ∈ strictSievePrimes z, ∀ a ∈ B p, a < p)
    (hCard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2) :
    (fCertSix:ℝ)/2*(L:ℝ)*sieveV z ≤ strictIntervalCount z B L := by
  have hv := sieveV_pos z
  have hf : (0:ℝ) < (fCertSix:ℝ) := by norm_num [fCertSix]
  have hlog : 0 < (Real.log z)^2 := sq_pos_of_pos (Real.log_pos (by linarith))
  have hden : (1:ℝ) ≤ sieveV z * (Real.log z)^2 := by
    have h := (Pass100.lower_both_global hz).1
    linarith
  have hzL : (rhoCertMinusSix:ℝ)*z^6 ≤ fCertSix/2*(L:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hL (show (0:ℝ) ≤ fCertSix/2 by positivity)
    rw [count_scale_six_cast] at hh
    have he : (fCertSix:ℝ)/2 * (2 * (rhoCertMinusSix:ℝ) / fCertSix * z^6) =
        (rhoCertMinusSix:ℝ)*z^6 := by field_simp [hf.ne']; ring
    rwa [he] at hh
  have he : (rhoCertMinusSix:ℝ)*z^6/(Real.log z)^2 ≤ fCertSix/2*(L:ℝ)*sieveV z := by
    apply (div_le_iff₀ hlog).mpr
    calc
      _ ≤ fCertSix/2*(L:ℝ) := hzL
      _ = fCertSix/2*(L:ℝ)*1 := by ring
      _ ≤ fCertSix/2*(L:ℝ)*(sieveV z*(Real.log z)^2) := by
        apply mul_le_mul_of_nonneg_left hden
        exact mul_nonneg (div_nonneg hf.le (by norm_num)) (Nat.cast_nonneg L)
      _ = _ := by ring
  have hlower := strict_interval_count_six hz B L hB hCard
  linarith only [hlower, he]

private theorem split_budget_six {z L V : ℝ} (hz : 1 < z) (hL : z ≤ L)
    (hV : 0 < V) (hv : 1 ≤ V*(Real.log z)^2) (hpow : z^3 ≤ L) :
    2*(z/linearCutoffSix)*((L/z+1)*(10*V)+25*z^2/(Real.log z)^2) < (fCertSix:ℝ)/2*L*V := by
  have hz0 : 0 < z := by linarith
  have hL0 : 0 < L := hz0.trans_le hL
  have hlog : 0 < (Real.log z)^2 := sq_pos_of_pos (Real.log_pos hz)
  have hratio : L/z+1 ≤ 2*L/z := by
    apply (le_div_iff₀ hz0).mpr
    field_simp [hz0.ne']
    nlinarith
  have hmain : 2*(z/linearCutoffSix)*((L/z+1)*(10*V)) ≤ (40/linearCutoffSix:ℝ)*L*V := by
    calc
      _ ≤ 2*(z/linearCutoffSix)*((2*L/z)*(10*V)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num [linearCutoffSix]; positivity)
        exact mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = _ := by field_simp [hz0.ne', linearCutoffSix]; ring
  have hbase : z^3/(Real.log z)^2 ≤ L*V := by
    apply (div_le_iff₀ hlog).mpr
    nlinarith [mul_le_mul_of_nonneg_left hv hL0.le]
  have herr : 2*(z/linearCutoffSix)*(25*z^2/(Real.log z)^2) ≤ (50/linearCutoffSix:ℝ)*L*V := by
    calc
      _ = (50/linearCutoffSix:ℝ)*(z^3/(Real.log z)^2) := by ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hbase (by norm_num [linearCutoffSix] :
        (0:ℝ) ≤ 50/linearCutoffSix)]
  have hLV : 0 < L*V := mul_pos hL0 hV
  rw [mul_add]
  norm_num only [linearCutoffSix, fCertSix, Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat] at hmain herr ⊢
  nlinarith only [hmain, herr, hLV]

private theorem support_survivor_six {z : ℝ} (hz : 4096 ≤ z) {ps : List ℕ} (hps : PrimeSupport ps)
    (hbase : ∀ p ∈ ps, 5 ≤ p) (hsize : (ps.toFinset.card:ℝ) ≤ z/linearCutoffSix)
    (B : ℕ → Finset ℕ) (hB : ∀ p ∈ ps.toFinset, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ ps.toFinset, (B p).card ≤ 2) (L : ℕ)
    (hL : (countScaleSix:ℝ)*z^6 ≤ (L:ℝ)) :
    ∃ n : ℕ, n < L ∧ ∀ p ∈ ps.toFinset, n%p ∉ B p := by
  classical
  let P := contourPrimeSupport z
  let Bsmall : ℕ → Finset ℕ := fun p => if p ∈ ps.toFinset then B p else ∅
  have hBs : ∀ p ∈ P, ∀ a ∈ Bsmall p, a < p := by
    intro p _ a ha
    by_cases hs : p ∈ ps.toFinset
    · exact hB p hs a (by simpa only [Bsmall, if_pos hs] using ha)
    · simp only [Bsmall, if_neg hs, Finset.not_mem_empty] at ha
  have hCs : ∀ p ∈ P, (Bsmall p).card ≤ 2 := by
    intro p _
    by_cases hs : p ∈ ps.toFinset
    · simpa only [Bsmall, if_pos hs] using hcard p hs
    · simp only [Bsmall, if_neg hs, Finset.card_empty, Nat.zero_le]
  obtain ⟨A, hA⟩ := pad_two_residue_sets P (fun p hp => by
    have hh := (mem_contourPrimeSupport.mp hp).2.1
    omega) Bsmall hBs hCs
  have hAb : ∀ p ∈ P, ∀ a ∈ A p, a < p := fun p hp => (hA p hp).2.1
  have hAc : ∀ p ∈ P, (A p).card = 2 := fun p hp => (hA p hp).2.2
  let Q := ps.toFinset.filter (fun q : ℕ => z ≤ (q:ℝ))
  have hQ : (Q.card:ℝ) ≤ z/linearCutoffSix :=
    (show (Q.card:ℝ) ≤ ps.toFinset.card by exact_mod_cast Finset.card_filter_le ps.toFinset _).trans hsize
  let U : ℝ := ((L:ℝ)/z+1)*(10*sieveV z)+25*z^2/(Real.log z)^2
  have hz0 : 0 < z := by linarith
  have hV := sieveV_pos z
  have hU : 0 ≤ U := by dsimp [U]; positivity
  by_contra! hnone
  have hcover : ∀ n ∈ smallSieveSurvivors P A L, ∃ q ∈ Q, n%q ∈ B q := by
    intro n hn
    obtain ⟨hnL, hnA⟩ := Finset.mem_filter.mp hn
    obtain ⟨q, hq, hnq⟩ := hnone n (Finset.mem_range.mp hnL)
    refine ⟨q, Finset.mem_filter.mpr ⟨hq, ?_⟩, hnq⟩
    by_contra hlarge
    have hqP : q ∈ P := mem_contourPrimeSupport.mpr
      ⟨hps.2 q (List.mem_toFinset.mp hq), hbase q (List.mem_toFinset.mp hq), lt_of_not_ge hlarge⟩
    apply hnA q hqP
    apply (hA q hqP).1
    simpa only [Bsmall, if_pos hq] using hnq
  have hupper := sifted_survivors_card_le_uniform_of_cover P Q A B L hU hcover
    (fun q hq => hcard q (Finset.mem_filter.mp hq).1) (by
      intro q hq a ha
      exact siftedResidueFiber_contour_bound hz A hAb hAc L q a
        (hps.2 q (List.mem_toFinset.mp (Finset.mem_filter.mp hq).1)) (Finset.mem_filter.mp hq).2)
  have hupper' : ((smallSieveSurvivors P A L).card:ℝ) ≤ 2*(z/linearCutoffSix)*U :=
    hupper.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by norm_num)) hU)
  have hlower : (fCertSix:ℝ)/2*(L:ℝ)*sieveV z ≤ (smallSieveSurvivors P A L).card := by
    have hh := count_at_length_six (show 19 ≤ z by linarith) A L hL
      (by simpa only [P, ← contourPrimeSupport_eq_strictSievePrimes z] using hAb)
      (by simpa only [P, ← contourPrimeSupport_eq_strictSievePrimes z] using fun p hp => (hAc p hp).le)
    simpa only [strictIntervalCount, smallSieveSurvivors, P, contourPrimeSupport_eq_strictSievePrimes] using hh
  have hsz : (1:ℝ) ≤ countScaleSix := by norm_num [countScaleSix]
  have hL6' := mul_le_mul_of_nonneg_right hsz (pow_nonneg hz0.le 6)
  rw [one_mul] at hL6'
  have hL6 := hL6'.trans hL
  have hz1 : 1 ≤ z := by linarith
  have hL1' := pow_le_pow_right₀ hz1 (by decide : (1:ℕ) ≤ 6)
  rw [pow_one] at hL1'
  have hL1 := hL1'.trans hL6
  have hL3 := (pow_le_pow_right₀ hz1 (by decide : (3:ℕ) ≤ 6)).trans hL6
  have hVlog : 1 ≤ sieveV z*(Real.log z)^2 := by
    have hh := (Pass100.lower_both_global (show 19 ≤ z by linarith)).1
    linarith
  exact (not_lt_of_ge (hlower.trans hupper')) (split_budget_six (by linarith) hL1 hV hVlog hL3)

private theorem support_pure_six_survivor {r : ℕ} (hr : 1 ≤ r) {ps : List ℕ} (hps : PrimeSupport ps)
    (hbase : ∀ p ∈ ps, 5 ≤ p) (hsize : ps.toFinset.card ≤ r)
    (B : ℕ → Finset ℕ) (hB : ∀ p ∈ ps.toFinset, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ ps.toFinset, (B p).card ≤ 2) :
    ∃ n : ℕ, n < supportConstantSix * r^6 ∧ ∀ p ∈ ps.toFinset, n%p ∉ B p := by
  let z : ℕ := linearCutoffSix * r
  let L : ℕ := countScaleSix * z^6
  have hZ : (4096:ℝ) ≤ z := by
    exact_mod_cast (show 4096 ≤ z from (by norm_num [linearCutoffSix] : 4096 ≤ linearCutoffSix).trans
      (by simpa only [mul_one] using Nat.mul_le_mul_left linearCutoffSix hr))
  have hR : (ps.toFinset.card:ℝ) ≤ (z:ℝ)/linearCutoffSix := by
    have hc : (0:ℝ) < linearCutoffSix := by norm_num [linearCutoffSix]
    apply (le_div_iff₀ hc).mpr
    exact_mod_cast (show ps.toFinset.card * linearCutoffSix ≤ z by
      dsimp [z]; rw [mul_comm (ps.toFinset.card)]; exact Nat.mul_le_mul_left _ hsize)
  have hLen : (countScaleSix:ℝ)*(z:ℝ)^6 ≤ L := by dsimp [L]; push_cast; exact le_rfl
  have h := support_survivor_six hZ hps hbase hR B hB hcard L hLen
  simpa only [L, z, supportConstantSix, mul_pow, mul_assoc] using h

/-- The sixth-power bound holds for arbitrary prime supports, independently of their largest prime. -/
theorem maxCover_pure_six {r : ℕ} (hr : 1 ≤ r) {ps : List ℕ} (hps : PrimeSupport ps)
    (hbase : ∀ p ∈ ps, 5 ≤ p) (hsize : ps.toFinset.card ≤ r) :
    maxCover ps < supportConstantSix * r^6 :=
  maxCover_lt_of_canonical_survivors hps _ (support_pure_six_survivor hr hps hbase hsize)

theorem wheel_pure_six {r : ℕ} (hr : 1 ≤ r) {ps : List ℕ} (hps : PrimeSupport ps)
    (hbase : ∀ p ∈ ps, 5 ≤ p) (hsize : ps.toFinset.card ≤ r) :
    pairedJacobsthal (6*ps.prod) ≤ 6*(supportConstantSix*r^6) ∧
    twinJacobsthal (6*ps.prod) ≤ 6*(supportConstantSix*r^6) := by
  classical
  apply paired_and_twin_of_bound hps hbase
  have hK : 0 < supportConstantSix := by norm_num [supportConstantSix, countScaleSix, linearCutoffSix]
  have hpow : 0 < r^6 := Nat.pow_pos (by omega)
  apply paired_bound_of_positive_count hps hbase (Nat.mul_pos hK hpow)
  intro B hB hcard
  obtain ⟨n, hn, hAvoid⟩ := support_pure_six_survivor hr hps hbase hsize B hB hcard
  exact Finset.card_pos.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hAvoid⟩⟩

theorem fivePrimeCoverMaximum_pure_six (r : ℕ) :
    fivePrimeCoverMaximum r ≤ supportConstantSix * r^6 := by
  classical
  obtain ⟨ps, hps, hLength, hbase, he⟩ := (fivePrimeCoverMaximum_exact r).2
  by_cases hr : 1 ≤ r
  · have hsize : ps.toFinset.card ≤ r := by rw [List.toFinset_card_of_nodup hps.1, hLength]
    simpa only [he] using (maxCover_pure_six hr hps hbase hsize).le
  · obtain rfl : r = 0 := by omega
    obtain rfl : ps = [] := List.length_eq_zero_iff.mp hLength
    have h0 : maxCover [] < 1 := maxCover_lt_of_canonical_survivors (by simp [PrimeSupport]) 1
      (fun _ _ _ => ⟨0, by decide, by simp⟩)
    rw [← he]
    omega

theorem oddCoverMaximum_pure_six {r : ℕ} (hr : 1 ≤ r) :
    oddCoverMaximum r ≤ 3*(supportConstantSix+1)*r^6 := by
  have h0 := fivePrimeCoverMaximum_pure_six r
  have h1 := (fivePrimeCoverMaximum_pure_six (r-1)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le r 1) _))
  have hpow : 1 ≤ r^6 := Nat.one_le_pow _ _ (by omega)
  have hlarge : 3*(supportConstantSix*r^6+1) ≤ 3*(supportConstantSix+1)*r^6 := by
    rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    exact Nat.mul_le_mul_left 3 (Nat.add_le_add_left hpow _)
  apply le_trans _ hlarge
  unfold oddCoverMaximum
  simp only [max_le_iff]
  omega

theorem pairedMaximum_pure_six {n : ℕ} (hn : 1 ≤ n) :
    pairedMaximum n ≤ pureConstantSix*n^6 := by
  have co {r : ℕ} (hr : r ≤ n) : fivePrimeCoverMaximum r ≤ supportConstantSix*n^6 :=
    (fivePrimeCoverMaximum_pure_six r).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _))
  have hpow : 1 ≤ n^6 := Nat.one_le_pow _ _ (by omega)
  have hlarge : 6*(supportConstantSix*n^6+1) ≤ pureConstantSix*n^6 := by
    unfold pureConstantSix
    rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    exact Nat.mul_le_mul_left 6 (Nat.add_le_add_left hpow _)
  unfold pairedMaximum
  apply le_trans _ hlarge
  simp only [max_le_iff]
  have h0 := co (r:=n) le_rfl
  have h1 := co (Nat.sub_le n 1)
  have h2 := co (Nat.sub_le n 2)
  omega

theorem pure_six_retains_sharp_asymptotic :
    (∀ n : ℕ, 1 ≤ n → pairedMaximum n ≤ pureConstantSix*n^6) ∧
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (pairedMaximum n : ℝ))
      (fun n : ℕ => (n : ℝ) ^ exponent) :=
  ⟨fun _ hn => pairedMaximum_pure_six hn, pairedMaximum_isBigO_rpow⟩

end
end TwinJacobsthal.OptionA

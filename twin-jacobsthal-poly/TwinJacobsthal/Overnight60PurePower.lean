import TwinJacobsthal.Overnight60Asymptotic
import TwinJacobsthal.Overnight60AffineUnions
import TwinJacobsthal.QGRatioLarge
import TwinJacobsthal.Pass125SelbergEnclosures
import TwinJacobsthal.Pass100VGlobal
import TwinJacobsthal.Pass101Wheel

namespace TwinJacobsthal.Overnight60
open scoped BigOperators
open Filter Asymptotics
noncomputable section

/-- The two strict prime-support definitions have identical membership. -/
theorem contourPrimeSupport_eq_strictSievePrimes (z : ℝ) :
    contourPrimeSupport z = strictSievePrimes z := by
  ext p
  rw [mem_contourPrimeSupport,mem_strictSievePrimes]

/-- The coarse positive product bounds suffice for the splitting argument. -/
theorem G2_reciprocal_le_ten_V {z : ℝ} (hz : 19 ≤ z) :
    1/G2 z ≤ 10*sieveV z := by
  have hl : 0 < (Real.log z)^2 := sq_pos_of_pos (Real.log_pos (by linarith))
  have hG := Pass101.G2_half_square (show 1 ≤ z by linarith)
  have hV := (Pass100.lower_both_global hz).1
  have hg : 0 < G2 z := (div_pos hl (by norm_num)).trans_le hG
  apply (div_le_iff₀ hg).mpr
  have hh := mul_le_mul_of_nonneg_left hG (sieveV_pos z).le
  nlinarith

/-- Only the large-cutoff Selberg quotient estimate is needed on this ray. -/
theorem Q6_div_G2_squared_upper_large {z : ℝ} (hz : 4096 ≤ z) :
    (Q6 z/G2 z)^2 ≤ 25*z^2/(Real.log z)^2 := by
  have hz1 : 1 < z := by linarith
  have hg : 0 < G2 z := (div_pos (sq_pos_of_pos (Real.log_pos hz1))
    (by norm_num : (0:ℝ)<18)).trans_le (Pass101.G2_half_square hz1.le)
  have hq : 0 ≤ Q6 z := by
    rw [← selbergQ6_cast_contour]
    exact_mod_cast Pass125.selbergQ6_nonneg (Q:=contourPrimeSupport z)
      (fun p hp => (mem_contourPrimeSupport.mp hp).2.1) z
  have hu : Q6 z/G2 z ≤ 5*z/Real.log z :=
    (div_le_div_iff₀ hg (Real.log_pos hz1)).mpr (Q6_log_le_five_mul_G2_large hz)
  have hh := pow_le_pow_left₀ (div_nonneg hq hg.le) hu 2
  simpa only [div_pow,mul_pow,show (5:ℝ)^2=25 by norm_num] using hh

/-- A large-prime residue fiber has a uniform real upper bound after the small sieve. -/
theorem siftedResidueFiber_contour_bound {z : ℝ} (hz : 4096 ≤ z)
    (B : ℕ → Finset ℕ)
    (hB : ∀ p ∈ contourPrimeSupport z, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ contourPrimeSupport z, (B p).card = 2)
    (L q a : ℕ) (hq : q.Prime) (hlarge : z ≤ (q:ℝ)) :
    ((siftedResidueFiber (contourPrimeSupport z) B L q a).card:ℝ) ≤
      ((L:ℝ)/z+1)*(10*sieveV z)+25*z^2/(Real.log z)^2 := by
  have hprime : ∀ p ∈ contourPrimeSupport z, p.Prime := fun p hp => (mem_contourPrimeSupport.mp hp).1
  have hcop : ∀ p ∈ contourPrimeSupport z, Nat.Coprime q p := by
    intro p hp
    apply (Nat.coprime_primes hq (hprime p hp)).mpr
    have hh := (mem_contourPrimeSupport.mp hp).2.2
    intro he
    subst q
    linarith
  have hh0 := contourSelberg_interval_bound_Q6_G2 (show 1<z by linarith)
    (fun p => affineResiduePreimage q a p (B p))
    (fun _ _ _ ha => affineResiduePreimage_bounded ha)
    (fun p hp => (affineResiduePreimage_card q a p (hprime p hp).pos (hcop p hp)
      (B p) (hB p hp)).trans (hcard p hp)) (L/q+1)
  have hh := hh0.trans (add_le_add_left (Q6_div_G2_squared_upper_large hz) _)
  have hqdiv : ((L/q+1:ℕ):ℝ) ≤ (L:ℝ)/z+1 := by
    push_cast
    apply add_le_add_right
    exact Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg L)
      (by linarith) hlarge)
  have hm := mul_le_mul_of_nonneg_left (G2_reciprocal_le_ten_V (by linarith : 19≤z))
    (Nat.cast_nonneg (L/q+1))
  have hn : ((siftedResidueFiber (contourPrimeSupport z) B L q a).card:ℝ) ≤
      (affineSiftedIndices (contourPrimeSupport z) B L q a).card := by
    exact_mod_cast siftedResidueFiber_card_le_affine (contourPrimeSupport z) B L q a
      (fun p hp => (hprime p hp).pos)
  calc
    _ ≤ _ := hn.trans hh
    _ ≤ ((L/q+1:ℕ):ℝ)*(10*sieveV z)+25*z^2/(Real.log z)^2 := by
      apply add_le_add_right
      simpa only [mul_one_div] using hm
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hqdiv (by have hv := sieveV_pos z; positivity)) _

/-- A coarse numerical margin leaves a positive survivor after all large-prime fibers. -/
theorem purePower_split_budget {z L V : ℝ} (hz : 1 < z) (hL : z ≤ L)
    (hV : 0 < V) (hv : 1 ≤ V*(Real.log z)^2) (hpow : z^3 ≤ L) :
    2*(z/1000000)*((L/z+1)*(10*V)+25*z^2/(Real.log z)^2) <
      (33/100000:ℝ)*L*V := by
  have hz0 : 0 < z := by linarith
  have hL0 : 0 < L := hz0.trans_le hL
  have hlog : 0 < (Real.log z)^2 := sq_pos_of_pos (Real.log_pos hz)
  have hratio : L/z+1 ≤ 2*L/z := by
    apply (le_div_iff₀ hz0).mpr
    field_simp [hz0.ne']
    nlinarith
  have hmain : 2*(z/1000000)*((L/z+1)*(10*V)) ≤ (40/1000000:ℝ)*L*V := by
    calc
      _ ≤ 2*(z/1000000)*((2*L/z)*(10*V)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = _ := by field_simp; ring
  have hbase : z^3/(Real.log z)^2 ≤ L*V := by
    apply (div_le_iff₀ hlog).mpr
    nlinarith [mul_le_mul_of_nonneg_left hv hL0.le]
  have herr : 2*(z/1000000)*(25*z^2/(Real.log z)^2) ≤ (50/1000000:ℝ)*L*V := by
    calc
      _ = (50/1000000)*(z^3/(Real.log z)^2) := by ring
      _ ≤ _ := by nlinarith
  have hLV : 0 < L*V := mul_pos hL0 hV
  rw [mul_add]
  nlinarith

/-- At the certified ray, a support of at most z/10^6 primes cannot exhaust the interval. -/
theorem support_survivor_at_linear_cutoff {z : ℝ} (hz : 19 ≤ z)
    (hlog : 515602114 ≤ Real.log z) {ps : List ℕ} (hps : PrimeSupport ps)
    (hbase : ∀ p ∈ ps, 5 ≤ p) (hsize : (ps.toFinset.card:ℝ) ≤ z/1000000)
    (B : ℕ → Finset ℕ) (hB : ∀ p ∈ ps.toFinset, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ ps.toFinset, (B p).card ≤ 2) (L : ℕ)
    (hL : z^exponent ≤ (L:ℝ)) :
    ∃ n : ℕ, n < L ∧ ∀ p ∈ ps.toFinset, n%p ∉ B p := by
  classical
  have hzlarge : 4096 ≤ z := by
    have hh := Real.log_le_self (show 0≤z by linarith)
    linarith
  let P := contourPrimeSupport z
  let Bsmall : ℕ → Finset ℕ := fun p => if p ∈ ps.toFinset then B p else ∅
  have hBs : ∀ p ∈ P, ∀ a ∈ Bsmall p, a < p := by
    intro p hp a ha
    by_cases hs : p ∈ ps.toFinset
    · exact hB p hs a (by simpa only [Bsmall,if_pos hs] using ha)
    · simp only [Bsmall,if_neg hs,Finset.not_mem_empty] at ha
  have hCs : ∀ p ∈ P, (Bsmall p).card ≤ 2 := by
    intro p hp
    by_cases hs : p ∈ ps.toFinset
    · simpa only [Bsmall,if_pos hs] using hcard p hs
    · simp only [Bsmall,if_neg hs,Finset.card_empty]; omega
  obtain ⟨A,hA⟩ := pad_two_residue_sets P (fun p hp => by
    have hh := (mem_contourPrimeSupport.mp hp).2.1; omega) Bsmall hBs hCs
  have hAb : ∀ p ∈ P, ∀ a ∈ A p, a < p := fun p hp => (hA p hp).2.1
  have hAc : ∀ p ∈ P, (A p).card = 2 := fun p hp => (hA p hp).2.2
  let Q := ps.toFinset.filter (fun q : ℕ => z ≤ (q:ℝ))
  have hQ : (Q.card:ℝ) ≤ z/1000000 :=
    (show (Q.card:ℝ) ≤ (ps.toFinset.card:ℝ) by
      exact_mod_cast Finset.card_filter_le ps.toFinset (fun q : ℕ => z ≤ (q:ℝ))).trans hsize
  let U : ℝ := ((L:ℝ)/z+1)*(10*sieveV z)+25*z^2/(Real.log z)^2
  have hU : 0 ≤ U := by dsimp [U]; have hv := sieveV_pos z; positivity
  by_contra! hnone
  have hcover : ∀ n ∈ smallSieveSurvivors P A L, ∃ q ∈ Q, n%q ∈ B q := by
    intro n hn
    obtain ⟨hnL,hnA⟩ := Finset.mem_filter.mp hn
    obtain ⟨q,hq,hnq⟩ := hnone n (Finset.mem_range.mp hnL)
    refine ⟨q,Finset.mem_filter.mpr ⟨hq,?_⟩,hnq⟩
    by_contra hlarge
    have hqP : q ∈ P := mem_contourPrimeSupport.mpr
      ⟨hps.2 q (List.mem_toFinset.mp hq),hbase q (List.mem_toFinset.mp hq),lt_of_not_ge hlarge⟩
    apply hnA q hqP
    apply (hA q hqP).1
    simpa only [Bsmall,if_pos hq] using hnq
  have hupper := sifted_survivors_card_le_uniform_of_cover P Q A B L hU hcover
    (fun q hq => hcard q (Finset.mem_filter.mp hq).1) (by
      intro q hq a ha
      exact siftedResidueFiber_contour_bound hzlarge A hAb hAc L q a
        (hps.2 q (List.mem_toFinset.mp (Finset.mem_filter.mp hq).1)) (Finset.mem_filter.mp hq).2)
  have hupper' : ((smallSieveSurvivors P A L).card:ℝ) ≤ 2*(z/1000000)*U :=
    hupper.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by norm_num)) hU)
  have hlower : (33/100000:ℝ)*(L:ℝ)*sieveV z ≤ (smallSieveSurvivors P A L).card := by
    have hh := Pass164.strict_count_at_2187_div_512 (show 1<z by linarith) hlog A
      (by simpa only [P,← contourPrimeSupport_eq_strictSievePrimes z] using hAb)
      (by simpa only [P,← contourPrimeSupport_eq_strictSievePrimes z] using fun p hp => (hAc p hp).le)
      L (by simpa only [exponent] using hL)
    simpa only [Pass128.strictIntervalCount,smallSieveSurvivors,P,
      ← contourPrimeSupport_eq_strictSievePrimes z] using hh
  have hL1 : z ≤ (L:ℝ) := by
    apply le_trans _ hL
    have hh := Real.rpow_le_rpow_of_exponent_le (show 1≤z by linarith)
      (show (1:ℝ)≤exponent by norm_num [exponent])
    simpa using hh
  have hL3 : z^3 ≤ (L:ℝ) := by
    apply le_trans _ hL
    have hh := Real.rpow_le_rpow_of_exponent_le (show 1≤z by linarith)
      (show (3:ℝ)≤exponent by norm_num [exponent])
    rw [← Real.rpow_natCast z 3]
    exact hh
  have hVlog : 1 ≤ sieveV z*(Real.log z)^2 := by
    have hh := (Pass100.lower_both_global hz).1
    linarith
  have hbudget := purePower_split_budget (show 1<z by linarith) hL1 (sieveV_pos z) hVlog hL3
  exact (not_lt_of_ge (hlower.trans hupper')) hbudget

/-- The actual maximal covered length has a uniform pure-power bound at a linear cutoff. -/
theorem maxCover_lt_linear_cutoff {z : ℝ} (hz : 19 ≤ z)
    (hlog : 515602114 ≤ Real.log z) {ps : List ℕ} (hps : PrimeSupport ps)
    (hbase : ∀ p ∈ ps, 5 ≤ p) (hsize : (ps.toFinset.card:ℝ) ≤ z/1000000) :
    maxCover ps < ⌈z^exponent⌉₊ := by
  apply maxCover_lt_of_canonical_survivors hps
  intro B hB hcard
  exact support_survivor_at_linear_cutoff hz hlog hps hbase hsize B hB hcard _ (Nat.le_ceil _)

/-- A uniform pure-power bound for every support of r primes at least five. -/
theorem maxCover_purePower_bound {r : ℕ} (hr : 1 ≤ r)
    (hlog : 515602114 ≤ Real.log (1000000*(r:ℝ)))
    {ps : List ℕ} (hps : PrimeSupport ps) (hbase : ∀ p ∈ ps, 5 ≤ p)
    (hcard : ps.toFinset.card = r) :
    (maxCover ps:ℝ) ≤ (2*(1000000:ℝ)^exponent)*(r:ℝ)^exponent := by
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hz : (19:ℝ) ≤ 1000000*(r:ℝ) := by linarith
  have hmax := maxCover_lt_linear_cutoff hz hlog hps hbase (by rw [hcard]; norm_num)
  have hmax' : (maxCover ps:ℝ) ≤ (⌈(1000000*(r:ℝ))^exponent⌉₊:ℝ) :=
    Nat.cast_le.mpr hmax.le
  have hpow : 1 ≤ (1000000*(r:ℝ))^exponent :=
    Real.one_le_rpow (by linarith) exponent_pos.le
  have hceil := (Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity : (0:ℝ)≤1000000*(r:ℝ)) exponent)).le
  have hh : (maxCover ps:ℝ) ≤ 2*(1000000*(r:ℝ))^exponent := by linarith
  rwa [Real.mul_rpow (by norm_num : (0:ℝ)≤1000000) (Nat.cast_nonneg r),← mul_assoc] at hh

/-- The logarithm-free asymptotic estimate, with no premise on the prime sizes. -/
theorem maxCover_family_isBigO_rpow (ps : ℕ → List ℕ)
    (hps : ∀ r, PrimeSupport (ps r)) (hbase : ∀ r p, p ∈ ps r → 5 ≤ p)
    (hcard : ∀ r, (ps r).toFinset.card = r) :
    (fun r : ℕ => (maxCover (ps r):ℝ)) =O[atTop]
      (fun r : ℕ => (r:ℝ)^exponent) := by
  have ht : Tendsto (fun r : ℕ => 1000000*(r:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun r => by have hr0 : (0:ℝ)≤r := Nat.cast_nonneg r; linarith)
      tendsto_natCast_atTop_atTop
  have hl := (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 515602114
  apply IsBigO.of_bound (2*(1000000:ℝ)^exponent)
  filter_upwards [eventually_ge_atTop 1,hl] with r hr hlog
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact maxCover_purePower_bound hr hlog (hps r) (hbase r) (hcard r)

end
end TwinJacobsthal.Overnight60

import TwinJacobsthal.Pass164Applications
import TwinJacobsthal.PrimorialFirstMoment
import TwinJacobsthal.Pass173Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace TwinJacobsthal.Overnight60
open scoped BigOperators
open Filter Asymptotics
noncomputable section

/-- One-based prime indexing. -/
def oneBasedPrime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n-1)

/-- The asymptotic exponent certified by the existing large-cutoff ray. -/
def exponent : ℝ := 2187/512

theorem exponent_pos : 0 < exponent := by norm_num [exponent]

theorem oneBasedPrime_prime (n : ℕ) : (oneBasedPrime n).Prime := Nat.prime_nth_prime _

theorem oneBasedPrime_ge_index (n : ℕ) : n ≤ oneBasedPrime n := by
  have h := Nat.add_two_le_nth_prime (n-1)
  change n-1+2 ≤ oneBasedPrime n at h
  omega

theorem oneBasedPrime_tendsto : Tendsto (fun n : ℕ => (oneBasedPrime n:ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun n => by exact_mod_cast oneBasedPrime_ge_index n)
    tendsto_natCast_atTop_atTop

theorem oneBasedPrime_log_tendsto :
    Tendsto (fun n : ℕ => Real.log (oneBasedPrime n:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp oneBasedPrime_tendsto

theorem oneBasedPrime_count {n : ℕ} (hn : 0 < n) :
    ((oneBasedPrime n+1).primesBelow).card = n := by
  unfold oneBasedPrime
  rw [Nat.primesBelow_succ,if_pos (Nat.prime_nth_prime _),
    Finset.card_insert_of_not_mem (Nat.not_mem_primesBelow _),Nat.primesBelow_card_eq_primeCounting',
    Nat.primeCounting'_nth_eq]
  omega

theorem strictSievePrimes_oneBasedPrime_card {n : ℕ} (hn : 2 ≤ n) :
    (strictSievePrimes ((oneBasedPrime n+1:ℕ):ℝ)).card = n-2 := by
  classical
  let P := (oneBasedPrime n+1).primesBelow
  have hp3 : 3 ≤ oneBasedPrime n := by
    have h := Nat.nth_monotone Nat.infinite_setOf_prime (show 1 ≤ n-1 by omega)
    simpa only [Nat.nth_prime_one_eq_three] using h
  have h2 : 2 ∈ P := Nat.mem_primesBelow.mpr ⟨by omega,Nat.prime_two⟩
  have h3 : 3 ∈ P.erase 2 := Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primesBelow.mpr ⟨by omega,Nat.prime_three⟩⟩
  have he : strictSievePrimes ((oneBasedPrime n+1:ℕ):ℝ) = (P.erase 2).erase 3 := by
    ext p
    simp only [mem_strictSievePrimes,Finset.mem_erase]
    constructor
    · rintro ⟨hp,h5,hl⟩
      exact ⟨by omega,by omega,Nat.mem_primesBelow.mpr ⟨by exact_mod_cast hl,hp⟩⟩
    · rintro ⟨h3,h2,hp⟩
      obtain ⟨hl,hprime⟩ := Nat.mem_primesBelow.mp hp
      refine ⟨hprime,?_,by exact_mod_cast hl⟩
      have htwo := hprime.two_le
      have h4 : p ≠ 4 := by intro h; subst p; norm_num at hprime
      omega
  rw [he,Finset.card_erase_of_mem h3,Finset.card_erase_of_mem h2]
  dsimp [P]
  rw [oneBasedPrime_count (by omega)]
  omega

/-- The large-cutoff ray gives a uniform real bound for every support
with the same number of primes, independent of its actual prime sizes. -/
theorem support_prime_power_bound {n : ℕ} (hn : 2 ≤ n)
    (hlog : 515602114 ≤ Real.log (oneBasedPrime n:ℝ))
    {ps : List ℕ} (hps : PrimeSupport ps) (hbase : ∀ p ∈ ps, 5 ≤ p)
    (hcard : ps.toFinset.card = n-2) :
    (pairedJacobsthal (6*ps.prod):ℝ) ≤ (12*2^exponent)*(oneBasedPrime n:ℝ)^exponent ∧
    (twinJacobsthal (6*ps.prod):ℝ) ≤ (12*2^exponent)*(oneBasedPrime n:ℝ)^exponent := by
  let p : ℝ := oneBasedPrime n
  have hp : 1 < p := by
    change (1:ℝ) < (oneBasedPrime n:ℝ)
    exact_mod_cast (oneBasedPrime_prime n).one_lt
  have hz : 1 < ((oneBasedPrime n+1:ℕ):ℝ) := by push_cast; linarith
  have hlog' : 515602114 ≤ Real.log ((oneBasedPrime n+1:ℕ):ℝ) :=
    hlog.trans (Real.log_le_log (by exact_mod_cast (oneBasedPrime_prime n).pos) (by push_cast; linarith))
  have hc : ps.toFinset.card = (strictSievePrimes ((oneBasedPrime n+1:ℕ):ℝ)).card :=
    hcard.trans (strictSievePrimes_oneBasedPrime_card hn).symm
  have hza : 0 ≤ ((oneBasedPrime n+1:ℕ):ℝ)^exponent := Real.rpow_nonneg (by positivity) _
  obtain ⟨ha0,hb0⟩ := Pass164.paired_and_twin_at_2187_div_512 hz hlog' hps hbase hc
  have hweak : ⌈((oneBasedPrime n+1:ℕ):ℝ)^exponent/320⌉₊ ≤
      ⌈((oneBasedPrime n+1:ℕ):ℝ)^exponent⌉₊ :=
    Nat.ceil_mono (div_le_self hza (by norm_num : (1:ℝ)≤320))
  have ha := ha0.trans (Nat.mul_le_mul_left 6 hweak)
  have hb := hb0.trans (Nat.mul_le_mul_left 6 hweak)
  have hceil := (Nat.ceil_lt_add_one hza).le
  have hpow : ((oneBasedPrime n+1:ℕ):ℝ)^exponent ≤ 2^exponent*p^exponent := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ)≤2) (le_trans (by norm_num : (0:ℝ)≤1) hp.le)]
    apply Real.rpow_le_rpow (by positivity) _ exponent_pos.le
    push_cast
    dsimp [p] at hp ⊢
    linarith
  have hpone : 1 ≤ p^exponent := Real.one_le_rpow hp.le exponent_pos.le
  have htwo : 1 ≤ (2:ℝ)^exponent := Real.one_le_rpow (by norm_num) exponent_pos.le
  have hprod : 1 ≤ 2^exponent*p^exponent := one_le_mul_of_one_le_of_one_le htwo hpone
  have ha' : (pairedJacobsthal (6*ps.prod):ℝ) ≤ 6*(⌈((oneBasedPrime n+1:ℕ):ℝ)^exponent⌉₊:ℕ) := by
    exact_mod_cast ha
  have hb' : (twinJacobsthal (6*ps.prod):ℝ) ≤ 6*(⌈((oneBasedPrime n+1:ℕ):ℝ)^exponent⌉₊:ℕ) := by
    exact_mod_cast hb
  change _ ≤ (12*2^exponent)*p^exponent ∧ _ ≤ (12*2^exponent)*p^exponent
  constructor <;> nlinarith only [ha',hb',hceil,hpow,hprod]

/-- An elementary asymptotic index estimate obtained from the certified
Chebyshev lower bound. No sharp prime-index constant is needed here. -/
theorem oneBasedPrime_le_eight_nlogn {n : ℕ} (hn : 4 ≤ n)
    (hlog : 800 ≤ Real.log (oneBasedPrime n:ℝ)) :
    (oneBasedPrime n:ℝ) ≤ 8*(n:ℝ)*Real.log (n:ℝ) := by
  let p : ℝ := oneBasedPrime n
  have hp : 0 < p := by
    change (0:ℝ) < (oneBasedPrime n:ℝ)
    exact_mod_cast (oneBasedPrime_prime n).pos
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hlog0 : 0 ≤ Real.log p := by change 800 ≤ Real.log p at hlog; linarith
  have hsum : Pass100.primeLogBefore (oneBasedPrime n+1) ≤ (n:ℝ)*Real.log p := by
    unfold Pass100.primeLogBefore
    calc
      _ ≤ ∑ _q ∈ (oneBasedPrime n+1).primesBelow, Real.log p := Finset.sum_le_sum fun q hq => by
        apply Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesBelow hq).pos)
        change (q:ℝ) ≤ (oneBasedPrime n:ℝ)
        exact_mod_cast (Nat.lt_succ_iff.mp (Nat.lt_of_mem_primesBelow hq))
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,oneBasedPrime_count (by omega)]
  have hθ := (Pass173.chebyshev_enclosure hlog).1
  have hpl : p ≤ 2*(n:ℝ)*Real.log p := by
    change (393713/400000:ℝ)*p ≤ _ at hθ
    nlinarith only [hθ,hsum,hp]
  have hroot : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hsquare := Real.sq_sqrt hp.le
  have hls : Real.log p ≤ 2*Real.sqrt p := by
    have h := Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ)<1/2)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  have hs : Real.sqrt p ≤ 4*(n:ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hls (show 0 ≤ 2*(n:ℝ) by positivity)
    nlinarith only [hpl,hmul,hsquare,hroot]
  have hpquad : p ≤ (4*(n:ℝ))^2 := by nlinarith only [hs,hsquare,hroot,hn0]
  have hlogquad := Real.log_le_log hp hpquad
  rw [Real.log_pow,Real.log_mul (by norm_num : (4:ℝ)≠0) hn0.ne'] at hlogquad
  norm_num only [Nat.cast_ofNat] at hlogquad
  have h4 : Real.log 4 ≤ Real.log (n:ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogbound : Real.log p ≤ 4*Real.log (n:ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hlogbound (show 0 ≤ 2*(n:ℝ) by positivity)
  change p ≤ _
  nlinarith only [hpl,hmul]

theorem oneBasedPrime_isBigO_nlogn :
    (fun n : ℕ => (oneBasedPrime n:ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ)*Real.log n) := by
  apply IsBigO.of_bound 8
  filter_upwards [eventually_ge_atTop 4,oneBasedPrime_log_tendsto.eventually_ge_atTop 800] with n hn hl
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))))]
  simpa only [mul_assoc] using oneBasedPrime_le_eight_nlogn hn hl

/-- Uniformity in the support allows every admissible support family to
inherit the certified prime-form asymptotic estimate. -/
theorem support_family_isBigO_prime (ps : ℕ → List ℕ)
    (hps : ∀ n, PrimeSupport (ps n)) (hbase : ∀ n p, p ∈ ps n → 5 ≤ p)
    (hcard : ∀ n, (ps n).toFinset.card = n-2) :
    (fun n : ℕ => (pairedJacobsthal (6*(ps n).prod):ℝ)) =O[atTop]
      (fun n : ℕ => (oneBasedPrime n:ℝ)^exponent) ∧
    (fun n : ℕ => (twinJacobsthal (6*(ps n).prod):ℝ)) =O[atTop]
      (fun n : ℕ => (oneBasedPrime n:ℝ)^exponent) := by
  have hbound := fun n hn hl => support_prime_power_bound hn hl (hps n) (hbase n) (hcard n)
  constructor
  · apply IsBigO.of_bound (12*2^exponent)
    filter_upwards [eventually_ge_atTop 2,oneBasedPrime_log_tendsto.eventually_ge_atTop 515602114] with n hn hl
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact (hbound n hn hl).1
  · apply IsBigO.of_bound (12*2^exponent)
    filter_upwards [eventually_ge_atTop 2,oneBasedPrime_log_tendsto.eventually_ge_atTop 515602114] with n hn hl
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact (hbound n hn hl).2

theorem support_family_isBigO_nlogn (ps : ℕ → List ℕ)
    (hps : ∀ n, PrimeSupport (ps n)) (hbase : ∀ n p, p ∈ ps n → 5 ≤ p)
    (hcard : ∀ n, (ps n).toFinset.card = n-2) :
    (fun n : ℕ => (pairedJacobsthal (6*(ps n).prod):ℝ)) =O[atTop]
      (fun n : ℕ => ((n:ℝ)*Real.log n)^exponent) ∧
    (fun n : ℕ => (twinJacobsthal (6*(ps n).prod):ℝ)) =O[atTop]
      (fun n : ℕ => ((n:ℝ)*Real.log n)^exponent) := by
  have hp := support_family_isBigO_prime ps hps hbase hcard
  have hg : ∀ᶠ n : ℕ in atTop, 0 ≤ (n:ℝ)*Real.log n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn))
  have hb := oneBasedPrime_isBigO_nlogn.rpow exponent_pos.le hg
  exact ⟨hp.1.trans hb,hp.2.trans hb⟩

/-- The primorial specialization uses the exact finite prime block already
shared with the first-moment theorems. -/
theorem primorial_isBigO_prime :
    (fun n : ℕ => (pairedJacobsthal (indexedPrimorial n):ℝ)) =O[atTop]
      (fun n : ℕ => (oneBasedPrime n:ℝ)^exponent) ∧
    (fun n : ℕ => (twinJacobsthal (indexedPrimorial n):ℝ)) =O[atTop]
      (fun n : ℕ => (oneBasedPrime n:ℝ)^exponent) := by
  have hc (n : ℕ) : (primeBlock 2 (n-2)).toFinset.card = n-2 := by
    rw [List.toFinset_card_of_nodup (primeBlock_support 2 (n-2)).1,primeBlock_length]
  have h := support_family_isBigO_prime (fun n => primeBlock 2 (n-2))
    (fun n => primeBlock_support 2 (n-2)) (fun _ _ hp => primeBlock_ge_five (by omega) hp) hc
  have he : ∀ᶠ n : ℕ in atTop, indexedPrimorial n = 6*(primeBlock 2 (n-2)).prod :=
    (eventually_ge_atTop 2).mono fun _ hn => indexedPrimorial_six hn
  exact ⟨h.1.congr' (he.mono fun _ h => congrArg (fun q => (pairedJacobsthal q:ℝ)) h.symm) Filter.EventuallyEq.rfl,
    h.2.congr' (he.mono fun _ h => congrArg (fun q => (twinJacobsthal q:ℝ)) h.symm) Filter.EventuallyEq.rfl⟩

theorem primorial_isBigO_nlogn :
    (fun n : ℕ => (pairedJacobsthal (indexedPrimorial n):ℝ)) =O[atTop]
      (fun n : ℕ => ((n:ℝ)*Real.log n)^exponent) ∧
    (fun n : ℕ => (twinJacobsthal (indexedPrimorial n):ℝ)) =O[atTop]
      (fun n : ℕ => ((n:ℝ)*Real.log n)^exponent) := by
  have hg : ∀ᶠ n : ℕ in atTop, 0 ≤ (n:ℝ)*Real.log n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn))
  have hb := oneBasedPrime_isBigO_nlogn.rpow exponent_pos.le hg
  exact ⟨primorial_isBigO_prime.1.trans hb,primorial_isBigO_prime.2.trans hb⟩

/-- A uniform logarithmic-index bound for arbitrary collections of r primes
at least five. The real coefficient is deliberately not optimized. -/
theorem support_rlogr_bound {r : ℕ} (hr : 2 ≤ r)
    (hlog : 515602114 ≤ Real.log (oneBasedPrime (r+2):ℝ))
    {ps : List ℕ} (hps : PrimeSupport ps) (hbase : ∀ p ∈ ps, 5 ≤ p)
    (hcard : ps.toFinset.card = r) :
    (pairedJacobsthal (6*ps.prod):ℝ) ≤ (12*2^exponent*32^exponent)*((r:ℝ)*Real.log r)^exponent ∧
    (twinJacobsthal (6*ps.prod):ℝ) ≤ (12*2^exponent*32^exponent)*((r:ℝ)*Real.log r)^exponent := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast (show 0<r by omega)
  have hlog0 : 0 ≤ Real.log (r:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤r by omega))
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hlog2 : Real.log 2 ≤ Real.log (r:ℝ) := Real.log_le_log (by norm_num) hr2
  have hlogshift : Real.log ((r+2:ℕ):ℝ) ≤ 2*Real.log (r:ℝ) := by
    have h := Real.log_le_log (by positivity : (0:ℝ)<((r+2:ℕ):ℝ))
      (show ((r+2:ℕ):ℝ) ≤ 2*(r:ℝ) by push_cast; linarith)
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hr0.ne'] at h
    linarith
  have hshift : ((r+2:ℕ):ℝ)*Real.log ((r+2:ℕ):ℝ) ≤ 4*(r:ℝ)*Real.log r := by
    have h := mul_le_mul (show ((r+2:ℕ):ℝ) ≤ 2*(r:ℝ) by push_cast; linarith)
      hlogshift (Real.log_nonneg (by exact_mod_cast (show 1≤r+2 by omega))) (by positivity)
    nlinarith only [h]
  have hp := oneBasedPrime_le_eight_nlogn (show 4≤r+2 by omega)
    (show 800 ≤ Real.log (oneBasedPrime (r+2):ℝ) by linarith only [hlog])
  have hprime : (oneBasedPrime (r+2):ℝ) ≤ 32*((r:ℝ)*Real.log r) := by
    nlinarith only [hp,hshift]
  have hs : 0 ≤ (r:ℝ)*Real.log r := mul_nonneg hr0.le hlog0
  have hpow : (oneBasedPrime (r+2):ℝ)^exponent ≤ 32^exponent*((r:ℝ)*Real.log r)^exponent := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ)≤32) hs]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hprime exponent_pos.le
  have hbound := support_prime_power_bound (show 2≤r+2 by omega) hlog hps hbase
    (show ps.toFinset.card = (r+2)-2 by simpa using hcard)
  have hmul := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 12*2^exponent by positivity)
  exact ⟨hbound.1.trans (by simpa only [mul_assoc] using hmul),
    hbound.2.trans (by simpa only [mul_assoc] using hmul)⟩

theorem support_family_isBigO_rlogr (ps : ℕ → List ℕ)
    (hps : ∀ r, PrimeSupport (ps r)) (hbase : ∀ r p, p ∈ ps r → 5 ≤ p)
    (hcard : ∀ r, (ps r).toFinset.card = r) :
    (fun r : ℕ => (pairedJacobsthal (6*(ps r).prod):ℝ)) =O[atTop]
      (fun r : ℕ => ((r:ℝ)*Real.log r)^exponent) ∧
    (fun r : ℕ => (twinJacobsthal (6*(ps r).prod):ℝ)) =O[atTop]
      (fun r : ℕ => ((r:ℝ)*Real.log r)^exponent) := by
  have hshift : Tendsto (fun r : ℕ => r+2) atTop atTop := by
    exact tendsto_atTop_mono (fun r => Nat.le_add_right r 2) tendsto_id
  have hlog := (oneBasedPrime_log_tendsto.comp hshift).eventually_ge_atTop 515602114
  have hev : ∀ᶠ r : ℕ in atTop,
      (pairedJacobsthal (6*(ps r).prod):ℝ) ≤ (12*2^exponent*32^exponent)*((r:ℝ)*Real.log r)^exponent ∧
      (twinJacobsthal (6*(ps r).prod):ℝ) ≤ (12*2^exponent*32^exponent)*((r:ℝ)*Real.log r)^exponent := by
    filter_upwards [eventually_ge_atTop 2,hlog] with r hr hl
    exact support_rlogr_bound hr hl (hps r) (hbase r) (hcard r)
  have hnonneg : ∀ᶠ r : ℕ in atTop, 0 ≤ ((r:ℝ)*Real.log r)^exponent := by
    filter_upwards [eventually_ge_atTop 1] with r hr
    exact Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hr))) _
  constructor
  · apply IsBigO.of_bound (12*2^exponent*32^exponent)
    filter_upwards [hev,hnonneg] with r hr hh
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs,abs_of_nonneg hh]
    exact hr.1
  · apply IsBigO.of_bound (12*2^exponent*32^exponent)
    filter_upwards [hev,hnonneg] with r hr hh
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs,abs_of_nonneg hh]
    exact hr.2

/-- Arbitrary two-residue covering families inherit the same r log r estimate. -/
theorem maxCover_family_isBigO_rlogr (ps : ℕ → List ℕ)
    (hps : ∀ r, PrimeSupport (ps r)) (hbase : ∀ r p, p ∈ ps r → 5 ≤ p)
    (hcard : ∀ r, (ps r).toFinset.card = r) :
    (fun r : ℕ => (maxCover (ps r):ℝ)) =O[atTop]
      (fun r : ℕ => ((r:ℝ)*Real.log r)^exponent) := by
  have hcmp : (fun r : ℕ => (maxCover (ps r):ℝ)) =O[atTop]
      (fun r : ℕ => (pairedJacobsthal (6*(ps r).prod):ℝ)) := by
    apply IsBigO.of_bound 1
    apply Filter.Eventually.of_forall
    intro r
    rw [one_mul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),
      Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    apply Nat.cast_le.mpr
    rw [pairedJacobsthal_six (hps r)
      (fun h => by have := hbase r 2 h; omega) (fun h => by have := hbase r 3 h; omega)]
    omega
  exact hcmp.trans (support_family_isBigO_rlogr ps hps hbase hcard).1

end
end TwinJacobsthal.Overnight60

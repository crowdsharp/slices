import Pass107.Density
import Pass98.RankinScale

namespace Subcubic.Pass107
open Pass98 Pass97 Pass95 Pass96 Oppermann
open scoped BigOperators

private theorem oddBoard_rankin_lower {f C₂ : ℝ → ℝ} {γ : ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂) (hform : LowerClosedFormInput γ f)
    (hM : TailDensity γ) (m K : ℕ) (hK : 0 < K)
    {z D ε C : ℝ} (hz : 100003 < z) (hD : z^2 ≤ D)
    (hs4 : Real.log D/Real.log z ≤ 4) (hε : 0 < ε) (hεmax : ε ≤ 1/74)
    (hC : 0 ≤ C) (hcoeff : C₂ ε ≤ C)
    (hadm : PrimeSetAdmissibleAt oddPrimeUniverse ∅ ε z)
    {R : ℝ} (hR : (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z D, |basicRemainder (oddBoard m K) d|) ≤ R)
    (hbracket : 0 < 2*Real.log (Real.log D/Real.log z-1)-
      3*Real.exp (-γ)*ε*C*Real.exp (2-Real.log D/Real.log z)) :
    (2*(K : ℝ))*((399/400)*lowerSieveKernel γ ε C z D)-R <
      (siftedSet (oddBoard m K) z).card := by
  have hs2 := lower_sieve_ratio_two_le (by linarith : 1 < z) hD
  have hspos : 0 < Real.log D/Real.log z := by linarith
  have hcancel := gamma_cancellation_lower hs2 hε.le hC (mul_nonneg (by norm_num : (0:ℝ) ≤ 400/399) (sieveDensity_pos z).le)
    (hform _ hs2 hs4) (hM z hz) hbracket
  have herr := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff hε.le)
      (Real.exp_pos 2).le) (sieveH_pos hspos).le
  have hmain := mul_le_mul_of_nonneg_left
    (sub_le_sub_left herr (f (Real.log D/Real.log z))) (sieveDensity_pos z).le
  have hbound : (399/400)*lowerSieveKernel γ ε C z D ≤ sieveDensity z*
      (f (Real.log D/Real.log z)-ε*C₂ ε*Real.exp 2*sieveH (Real.log D/Real.log z)) :=
    by unfold lowerSieveKernel; nlinarith only [hcancel,hmain]
  have hscaled := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2*(K : ℝ))
  have hne : (oddBoard m K).Nonempty := Finset.card_pos.mp (by rwa [oddBoard_card])
  have hraw := odd_prime_lower_from_published hlower hne (fun _ ha => oddBoard_mem_positive ha)
    (fun _ ha => oddBoard_mem_odd ha) (by linarith : 2 < z) hD hε hεmax hadm
  rw [oddBoard_card] at hraw
  nlinarith only [hscaled,hraw,hR]

/-- A Rankin bound at each log-sieve endpoint controls the actual sifted mass
on the entire subinterval of a corrected window. -/
theorem lower_on_band_at_epsilon {i : Fin 8} {x a L H s c G m b K B E : ℝ} {f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hform : LowerClosedFormInput Real.eulerMascheroniConstant f)
    (hM : TailDensity Real.eulerMascheroniConstant)
    (hpartial : PartialMertensInput 100000 (7/25000)) (hC : C₂ (7/25000) ≤ 110)
    (hx : 1 ≤ x) (hi : inWindow i (X x)) (hai : siftExponent i = a)
    (hL : L ≤ Real.log (X x)) (hH : Real.log (X x) ≤ H)
    (ha : 0<a) (hL0 : 0<L) (hs : 2≤s) (hs4 : s≤4)
    (hu₀ : Real.log 100000 ≤ a*L)
    (hG₀ : rankinExplicitLogBound (65528347/10000000) s (a*L) ≤ G)
    (hG₁ : rankinExplicitLogBound (65528347/10000000) s (a*H) ≤ G)
    (hG : Real.exp G ≤ c) (hc : 0≤c)
    (hm : m ≤ 1-1/(2*(a*L)^2)) (hm0 : 0≤m)
    (hb : b ≤ (2*Real.log (s-1)-3*Real.exp (-Real.eulerMascheroniConstant)*(7/25000)*110*
      Real.exp (2-s))/s) (hbpos : 0<b) (hK : K*a ≤ m*b) (hK0 : 0<K)
    (hδ : 0<5/9-a*s) (hdec : 1 < (5/9-a*s)*L)
    (hexp : Real.exp (-((5/9-a*s)*L)) ≤ E)
    (hB : (9/4)*c*((444445/1000000)*(4/9)*E*L) ≤ B)
    (hnum : (2*(((windowTerms i).lowerSieve:ℝ)-((windowTerms i).remainder:ℝ))-weight i/80) ≤
      weight i*((399/400)*(1-1/10^14)*K-B)) :
    (2*(((windowTerms i).lowerSieve:ℝ)-((windowTerms i).remainder:ℝ))-weight i/80)*countScale x ≤ siftedMass i x := by
  have hstart := window_start_le hi
  have hX : 1 < X x := lt_of_lt_of_le (by norm_num [windowStart]) hstart
  have hlog := Real.log_pos hX
  have hz := window_sifting_level i hi
  change 100003 < level i x at hz
  have hzp : 0 < level i x := by linarith
  have hz1 : 1 ≤ level i x := by linarith
  have hlogz := Real.log_pos (by linarith only [hz] : 1 < level i x)
  have hratio : Real.log ((level i x)^s)/Real.log (level i x) = s := by
    rw [Real.log_rpow hzp, mul_div_cancel_right₀ _ hlogz.ne']
  have hD : (level i x)^2 ≤ (level i x)^s := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hz1 hs
  have hw : 2 ≤ U x - X x := uniform_power_interval_width (base_large hx hstart) (by norm_num)
  have hboard := oddRealInterval_eq_board hX.le hw
  have hcard := oddRealInterval_card hX.le hw
  have hA := (board_card_bounds hx hstart).1
  have hder : 0 < derivative x := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  have hn : 0 < (board x).card := by
    exact_mod_cast (show (0:ℝ) < (board x).card by linarith only [hder,hA])
  have halog : Real.log (level i x) = a*Real.log (X x) := by
    rw [← hai]; exact Real.log_rpow (zero_lt_one.trans hX) _
  have hratioR := mertens_rankin_remainder_ratio_of_endpoint_budgets hpartial
    (firstOddIndex (X x)) (oddIndexLimit (U x)-firstOddIndex (X x))
    (by linarith only [hz] : 100000 ≤ level i x) (by linarith only [hs] : 0<s)
    hu₀ (by rw [halog]; exact mul_le_mul_of_nonneg_left hL ha.le)
    (by rw [halog]; exact mul_le_mul_of_nonneg_left hH ha.le) hG₀ hG₁ hG
  have hR := (div_lt_iff₀ (Real.rpow_pos_of_pos hzp s)).mp hratioR
  have hl := mul_le_mul_of_nonneg_left hL ha.le
  have hker := kernel_bound (a := a) (s := s) hX ha (by linarith only [hs])
    (mul_pos ha hL0) hl hm hm0 hb hbpos.le hK
  have hrem := rankin_scale hx ha hs (by rw [← hai]; exact le_trans (by norm_num) hz.le)
    hL0 hL hδ hdec hexp hc hB
  have hbr := (le_div_iff₀ (by linarith only [hs] : 0<s)).mp hb
  have hbr' : 0 < 2*Real.log (s-1) - 3*Real.exp (-Real.eulerMascheroniConstant)*(7/25000)*110*Real.exp (2-s) :=
    lt_of_lt_of_le (mul_pos hbpos (by linarith only [hs])) hbr
  have hraw := oddBoard_rankin_lower hlower hform hM (firstOddIndex (X x))
    (oddIndexLimit (U x)-firstOddIndex (X x)) (hcard ▸ hn)
    (by linarith only [hz] : 100003 < level i x) hD (by rw [hratio]; exact hs4)
    (by norm_num : (0:ℝ)<7/25000) (by norm_num : (7/25000:ℝ) ≤ 1/74) (by norm_num : (0:ℝ)≤110)
    hC (odd_prime_admissible_of_partial_mertens hpartial
      (by norm_num) (by norm_num) (by linarith only [hz])) hR.le (by rw [hratio]; exact hbr')
  rw [← hboard, ← hcard] at hraw
  rw [← hai] at hker hrem
  have hk := hker
  have hmain := mul_le_mul (show (1-1/10^14)*derivative x ≤ 2*((board x).card:ℝ) by linarith only [hA])
    hk (div_nonneg hK0.le hlog.le) (by positivity)
  change c*(level i x)^s ≤ B*countScale x at hrem
  change 2*((board x).card:ℝ)*((399/400)*_) - _ < ((siftedSet (board x) (level i x)).card:ℝ) at hraw
  have he : (1-1/10^14)*derivative x*(K/Real.log (X x)) = ((1-1/10^14)*K)*countScale x := by
    unfold derivative countScale X; ring
  rw [he] at hmain
  have hcount : ((399/400)*(1-1/10^14)*K-B)*countScale x ≤ ((siftedSet (board x) (level i x)).card:ℝ) := by
    nlinarith only [hraw, hmain, hrem]
  have hweight : 0 ≤ weight i := le_of_lt (by exact_mod_cast (window_arithmetic i).2.2.1)
  exact (mul_le_mul_of_nonneg_right hnum (scale_pos hx hstart).le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcount hweight)

end Subcubic.Pass107

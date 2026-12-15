import RamanujanPrimesDag.Specs
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RamanujanPrimesDag.SmallCasesPrefix
open RamanujanPrimesDag.Specs
open Real Nat
open scoped Classical

private theorem growthReal {x : ℝ} (hx : 2048 ≤ x) :
    x * (2*x) ^ (Real.sqrt (2*x) + 3) * 4 ^ (2*x/3) ≤ (4 : ℝ) ^ x := by
  have hx₀ : 0 < x := by linarith
  let u := Real.sqrt (x/2048)
  have hu : 1 ≤ u := Real.one_le_sqrt.mpr (by linarith)
  have hu₀ : 0 < u := by linarith
  have hu2 : u^2 = x/2048 := Real.sq_sqrt (by positivity)
  have hsplit : x = 2048 * u^2 := by rw [hu2]; ring
  have hroot : Real.sqrt (2*x) = 64*u := by
    have h : 2*x = (64*u)^2 := by linear_combination 2*hsplit
    rw [h, Real.sqrt_sq (by positivity)]
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogu := Real.log_le_sub_one_of_pos hu₀
  have hlx : Real.log x ≤ 11 * Real.log 2 * u := by
    have he : Real.log x = 11*Real.log 2 + 2*Real.log u := by
      rw [hsplit, show (2048 : ℝ) = 2^(11 : ℕ) by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num
    have hcoeff : (2:ℝ) ≤ 11 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith only [he, hlogu, mul_nonneg (sub_nonneg.mpr hcoeff) (sub_nonneg.mpr hu)]
  have hlog₂x : Real.log (2*x) ≤ 12*Real.log 2*u := by
    rw [Real.log_mul (by norm_num) hx₀.ne']
    nlinarith only [hlx, mul_nonneg hl₂.le (sub_nonneg.mpr hu)]
  have hmul : (Real.sqrt (2*x)+3) * Real.log (2*x) ≤ (67*12) * Real.log 2 * u^2 := by
    have h₁ : Real.sqrt (2*x)+3 ≤ 67*u := by rw [hroot]; linarith
    have h₂ : 0 ≤ Real.log (2*x) := Real.log_nonneg (by linarith)
    calc
      _ ≤ (67*u) * (12*Real.log 2*u) := mul_le_mul h₁ hlog₂x h₂ (by positivity)
      _ = _ := by ring
  have hlin : Real.log x ≤ 11 * Real.log 2 * u^2 := by
    refine hlx.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith only [mul_nonneg hu₀.le (sub_nonneg.mpr hu)]
  have hlog₄ : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, Real.log_pow]
    norm_num
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow (by positivity), hlog₄]
  have hscale : Real.log 2*x = 2048*(Real.log 2*u^2) := by rw [hsplit]; ring
  nlinarith only [hlin, hmul, hscale, mul_nonneg hl₂.le (sq_nonneg u)]

private theorem growthNat {n : ℕ} (hn : 2048 ≤ n) :
    n * (2*n) ^ (Nat.sqrt (2*n) + 3) * 4 ^ (2*n/3) ≤ 4 ^ n := by
  rw [← @Nat.cast_le ℝ]
  simp only [Nat.cast_mul, Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_ofNat]
  refine le_trans ?_ (growthReal (by exact_mod_cast hn))
  gcongr
  · have h : 0 < 2*n := by omega
    exact_mod_cast h
  · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_comm] using
      add_le_add_right (show (↑((2*n).sqrt) : ℝ) ≤ Real.sqrt ↑(2*n)
        from Real.nat_sqrt_le_real_sqrt) (3 : ℝ)
  · norm_num
  · exact Nat.cast_div_le.trans (by norm_cast)

private theorem upperBinom (n : ℕ) (hn : 2 < n)
    (hcount : ((Finset.Icc (n+1) (2*n)).filter Nat.Prime).card ≤ 3) :
    centralBinom n ≤ (2*n) ^ (Nat.sqrt (2*n)+3) * 4 ^ (2*n/3) := by
  have hpos : 0 < 2*n := by omega
  let s := (Finset.range (2*n/3+1)).filter Nat.Prime
  let t := (Finset.Icc (n+1) (2*n)).filter Nat.Prime
  let f (p : ℕ) := p ^ (centralBinom n).factorization p
  have hst : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have h₁ := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have h₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    omega
  have hprod : centralBinom n = (∏ p ∈ s, f p) * ∏ p ∈ t, f p := by
    rw [← Finset.prod_union hst, ← n.prod_pow_factorization_centralBinom]
    symm
    apply Finset.prod_subset
    · intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · have := Finset.mem_range.mp (Finset.mem_filter.mp h).1
        exact Finset.mem_range.mpr (by omega)
      · exact Finset.mem_range.mpr (by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
          omega)
    · intro p hp hnot
      have hp₀ := Finset.mem_range.mp hp
      by_cases hprime : p.Prime
      · have hp₁ : 2*n < 3*p := by
          by_contra h
          have hs : p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩
          exact hnot (Finset.mem_union.mpr (Or.inl hs))
        have hp₂ : p ≤ n := by
          by_contra h
          have ht : p ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hprime⟩
          exact hnot (Finset.mem_union.mpr (Or.inr ht))
        exact by simp only [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hp₂ hp₁, pow_zero]
      · exact by simp only [f, Nat.factorization_eq_zero_of_not_prime _ hprime, pow_zero]
  have hlo : (∏ p ∈ s, f p) ≤ (2*n) ^ Nat.sqrt (2*n) * 4 ^ (2*n/3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not s (· ≤ Nat.sqrt (2*n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod fun p _ => (?_ : f p ≤ 2*n)).trans ?_
      · exact Nat.pow_factorization_choose_le hpos
      · have hcard : (s.filter (· ≤ Nat.sqrt (2*n))).card ≤ Nat.sqrt (2*n) := by
          have hsubset : s.filter (· ≤ Nat.sqrt (2*n)) ⊆ Finset.Icc 1 (Nat.sqrt (2*n)) := by
            intro p hp
            obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hp
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp h₁).2.one_lt.le, h₂⟩
          simpa using Finset.card_le_card hsubset
        rw [Finset.prod_const]
        exact pow_right_mono₀ hpos hcard
    · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hp
        refine (pow_right_mono₀ (Finset.mem_filter.mp h₁).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h₂))
      · exact Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) fun p hp _ =>
          (Finset.mem_filter.mp hp).2.one_lt.le
  have hhi : (∏ p ∈ t, f p) ≤ (2*n)^3 := by
    refine (Finset.prod_le_prod fun _ _ => Nat.pow_factorization_choose_le hpos).trans ?_
    rw [Finset.prod_const]
    exact pow_right_mono₀ hpos hcount
  rw [hprod, pow_add, mul_right_comm]
  exact mul_le_mul' hlo hhi

private theorem atLeastFour (m : ℕ) (hm : 4096 ≤ m) : 4 ≤ shortPrimeCount m := by
  let n := m / 2
  have hn : 2048 ≤ n := by dsimp [n]; omega
  have hcnt : 4 ≤ ((Finset.Icc (n+1) (2*n)).filter Nat.Prime).card := by
    by_contra hc
    have hsmall := upperBinom n (by omega) (by omega)
    have hlarge := Nat.four_pow_lt_mul_centralBinom n (by omega)
    have hcontra : n * centralBinom n ≤ 4^n := calc
      _ ≤ n * ((2*n) ^ (Nat.sqrt (2*n)+3) * 4 ^ (2*n/3)) := Nat.mul_le_mul_left _ hsmall
      _ ≤ _ := by simpa only [mul_assoc] using growthNat hn
    exact (not_lt_of_ge hcontra) hlarge
  refine hcnt.trans (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨h, hp⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h).1,
    (Finset.mem_Icc.mp h).2.trans (by dsimp [n]; omega)⟩, hp⟩

-- Finite count certificates
private def trial (p : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => !(p % (k + 2) == 0) && trial p k

private theorem trial_no_divisor {p k d : ℕ} (h : trial p k = true) (h₂ : 2 ≤ d)
    (hd : d ≤ k + 1) : ¬ d ∣ p := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [trial, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    by_cases he : d = k + 2
    · subst d
      exact fun dvd => h.1 (Nat.mod_eq_zero_of_dvd dvd)
    · exact ih h.2 (by omega)

private def passes (p bound : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < (bound+1)*(bound+1)) && trial p (bound - 1)

private theorem prime_of_passes {p bound : ℕ} (hp : passes p bound = true) : p.Prime := by
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at hp
  refine Nat.prime_def_le_sqrt.mpr ⟨hp.1.1, fun d h₂ hd => ?_⟩
  have hs := Nat.sqrt_lt.mpr hp.1.2
  exact trial_no_divisor hp.2 h₂ (by omega)

private def discard (p d : ℕ) : Bool := decide (2 ≤ d) && decide (d < p) && (p % d == 0)

private theorem composite_of_discard {p d : ℕ} (h : discard p d = true) : ¬p.Prime := by
  simp only [discard, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact fun hp => (Nat.prime_def_lt'.mp hp).2 d h.1.1 h.1.2 (Nat.dvd_of_mod_eq_zero h.2)

private def scan : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, count, _ => some count
  | fuel + 1, n, count, data =>
    let p := 2*n+1
    let label := data % 2048
    if discard p label then scan fuel (n+1) count (data >>> 11)
    else if passes p (label - 1024) then scan fuel (n+1) (count+1) (data >>> 11)
    else none

private theorem countStep (n : ℕ) (hn : 1 ≤ n) :
    Nat.count Nat.Prime (2*(n+1)+1) =
      Nat.count Nat.Prime (2*n+1) + (if Nat.Prime (2*n+1) then 1 else 0) := by
  have hnprime : ¬Nat.Prime (2*(n+1)) := by
    intro hp
    exact ((Nat.prime_def_lt'.mp hp).2 2 (by decide) (by omega)) ⟨n+1, rfl⟩
  rw [Nat.count_succ, if_neg hnprime, Nat.add_zero, show 2*(n+1) = (2*n+1)+1 by omega, Nat.count_succ]

private theorem scan_sound (fuel n count out data : ℕ) (hn : 1 ≤ n)
    (hcount : Nat.count Nat.Prime (2*n+1) = count)
    (h : scan fuel n count data = some out) :
    Nat.count Nat.Prime (2*(n+fuel)+1) = out := by
  induction fuel generalizing n count data with
  | zero => simpa [scan, hcount] using h
  | succ fuel ih =>
    rw [show n + (fuel + 1) = n + 1 + fuel by omega]
    simp only [scan] at h
    split at h
    · rename_i hd
      exact ih _ _ _ (by omega) (by rw [countStep n hn, hcount,
        if_neg (composite_of_discard hd), Nat.add_zero]) h
    · split at h
      · rename_i hp
        exact ih _ _ _ (by omega) (by rw [countStep n hn, hcount, if_pos (prime_of_passes hp)]) h
      · contradiction

private theorem countThree : Nat.count Nat.Prime (2*1+1) = 1 := by
  norm_num [Nat.count_succ, Nat.prime_two, show ¬ Nat.Prime 0 by decide,
    show ¬ Nat.Prime 1 by decide]

private theorem piNat_eq_count (m : ℕ) : piNat m = Nat.count Nat.Prime (m + 1) := by
  rw [piNat, Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩

private theorem splitCount (m : ℕ) :
    shortPrimeCount m + piNat (m/2) = piNat m := by
  let all := (Finset.Icc 1 m).filter Nat.Prime
  have h₁ : all.filter (fun p => m / 2 < p) =
      (Finset.Icc (m / 2 + 1) m).filter Nat.Prime := by
    ext p
    simp only [all, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨_, hm⟩, hp⟩, hmid⟩
      exact ⟨⟨by omega, hm⟩, hp⟩
    · rintro ⟨⟨hmid, hm⟩, hp⟩
      exact ⟨⟨⟨by omega, hm⟩, hp⟩, by omega⟩
  have h₂ : all.filter (fun p => ¬ m / 2 < p) = (Finset.Icc 1 (m / 2)).filter Nat.Prime := by
    ext p
    simp only [all, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hp₁, _⟩, hp⟩, hmid⟩
      exact ⟨⟨hp₁, by omega⟩, hp⟩
    · rintro ⟨⟨hp₁, hmid⟩, hp⟩
      exact ⟨⟨⟨hp₁, hmid.trans (Nat.div_le_self _ _)⟩, hp⟩, by omega⟩
  simpa only [h₁, h₂, all, shortPrimeCount, piNat] using
    (Finset.card_filter_add_card_filter_not (s := all) (p := fun p => m / 2 < p))

private theorem piMono {a b : ℕ} (h : a ≤ b) : piNat a ≤ piNat b := by
  rw [piNat_eq_count, piNat_eq_count]
  exact Nat.count_monotone Nat.Prime (by omega)

private theorem piPaper (m : ℕ) (hm : 2 ≤ m) :
    piNat m = Nat.count Nat.Prime (2*((m+1)/2)+1) := by
  rw [piNat_eq_count]
  rcases (show m+1 = 2*((m+1)/2)+1 ∨ m+2 = 2*((m+1)/2)+1 by omega) with he | he
  · rw [← he]
  · have hn : ¬ Nat.Prime (m+1) := by
      intro hp
      exact (Nat.prime_def_lt'.mp hp).2 2 (by decide) (by omega) ⟨(m+1)/2, by omega⟩
    rw [← he]
    simpa only [if_neg hn, Nat.add_zero] using (Nat.count_succ Nat.Prime (m+1)).symm

private theorem shortBlock {m lo hi p q : ℕ} (hl : lo ≤ m) (hh : m ≤ hi)
    (hp : piNat lo = p) (hq : piNat (hi/2) = q) : p ≤ shortPrimeCount m + q := by
  have hlo := piMono hl
  have hhi := piMono (show m/2 ≤ hi/2 by omega)
  rw [hp] at hlo
  rw [hq] at hhi
  have := splitCount m
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count3 : Nat.count Nat.Prime (2*3+1) = 3 :=
  scan_sound 2 1 1 3 0x201401 (by decide) countThree (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count5 : Nat.count Nat.Prime (2*5+1) = 4 :=
  scan_sound 2 3 3 4 0x1c02 (by decide) count3 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count6 : Nat.count Nat.Prime (2*6+1) = 5 :=
  scan_sound 1 5 4 5 0x403 (by decide) count5 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count7 : Nat.count Nat.Prime (2*7+1) = 6 :=
  scan_sound 1 6 5 6 0x403 (by decide) count6 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count8 : Nat.count Nat.Prime (2*8+1) = 6 :=
  scan_sound 1 7 6 6 0x3 (by decide) count7 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count9 : Nat.count Nat.Prime (2*9+1) = 7 :=
  scan_sound 1 8 6 7 0x404 (by decide) count8 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count10 : Nat.count Nat.Prime (2*10+1) = 8 :=
  scan_sound 1 9 7 8 0x404 (by decide) count9 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count11 : Nat.count Nat.Prime (2*11+1) = 8 :=
  scan_sound 1 10 8 8 0x3 (by decide) count10 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count13 : Nat.count Nat.Prime (2*13+1) = 9 :=
  scan_sound 2 11 8 9 0x2c04 (by decide) count11 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count14 : Nat.count Nat.Prime (2*14+1) = 9 :=
  scan_sound 1 13 9 9 0x3 (by decide) count13 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count15 : Nat.count Nat.Prime (2*15+1) = 10 :=
  scan_sound 1 14 9 10 0x405 (by decide) count14 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count16 : Nat.count Nat.Prime (2*16+1) = 11 :=
  scan_sound 1 15 10 11 0x405 (by decide) count15 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count17 : Nat.count Nat.Prime (2*17+1) = 11 :=
  scan_sound 1 16 11 11 0x3 (by decide) count16 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count18 : Nat.count Nat.Prime (2*18+1) = 11 :=
  scan_sound 1 17 11 11 0x5 (by decide) count17 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count19 : Nat.count Nat.Prime (2*19+1) = 12 :=
  scan_sound 1 18 11 12 0x406 (by decide) count18 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count20 : Nat.count Nat.Prime (2*20+1) = 12 :=
  scan_sound 1 19 12 12 0x3 (by decide) count19 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count21 : Nat.count Nat.Prime (2*21+1) = 13 :=
  scan_sound 1 20 12 13 0x406 (by decide) count20 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count23 : Nat.count Nat.Prime (2*23+1) = 14 :=
  scan_sound 2 21 13 14 0x1c06 (by decide) count21 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count24 : Nat.count Nat.Prime (2*24+1) = 15 :=
  scan_sound 1 23 14 15 0x406 (by decide) count23 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count26 : Nat.count Nat.Prime (2*26+1) = 15 :=
  scan_sound 2 24 15 15 0x1807 (by decide) count24 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count27 : Nat.count Nat.Prime (2*27+1) = 16 :=
  scan_sound 1 26 15 16 0x407 (by decide) count26 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count29 : Nat.count Nat.Prime (2*29+1) = 16 :=
  scan_sound 2 27 16 16 0x1805 (by decide) count27 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count30 : Nat.count Nat.Prime (2*30+1) = 17 :=
  scan_sound 1 29 16 17 0x407 (by decide) count29 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count31 : Nat.count Nat.Prime (2*31+1) = 18 :=
  scan_sound 1 30 17 18 0x407 (by decide) count30 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count32 : Nat.count Nat.Prime (2*32+1) = 18 :=
  scan_sound 1 31 18 18 0x3 (by decide) count31 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count33 : Nat.count Nat.Prime (2*33+1) = 18 :=
  scan_sound 1 32 18 18 0x5 (by decide) count32 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count35 : Nat.count Nat.Prime (2*35+1) = 19 :=
  scan_sound 2 33 18 19 0x1c08 (by decide) count33 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count36 : Nat.count Nat.Prime (2*36+1) = 20 :=
  scan_sound 1 35 19 20 0x408 (by decide) count35 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count37 : Nat.count Nat.Prime (2*37+1) = 21 :=
  scan_sound 1 36 20 21 0x408 (by decide) count36 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count38 : Nat.count Nat.Prime (2*38+1) = 21 :=
  scan_sound 1 37 21 21 0x3 (by decide) count37 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count39 : Nat.count Nat.Prime (2*39+1) = 21 :=
  scan_sound 1 38 21 21 0x7 (by decide) count38 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count41 : Nat.count Nat.Prime (2*41+1) = 22 :=
  scan_sound 2 39 21 22 0x1c08 (by decide) count39 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count43 : Nat.count Nat.Prime (2*43+1) = 23 :=
  scan_sound 2 41 22 23 0x2c09 (by decide) count41 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count44 : Nat.count Nat.Prime (2*44+1) = 23 :=
  scan_sound 1 43 23 23 0x3 (by decide) count43 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count46 : Nat.count Nat.Prime (2*46+1) = 24 :=
  scan_sound 2 44 23 24 0x3c09 (by decide) count44 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count47 : Nat.count Nat.Prime (2*47+1) = 24 :=
  scan_sound 1 46 24 24 0x3 (by decide) count46 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count48 : Nat.count Nat.Prime (2*48+1) = 24 :=
  scan_sound 1 47 24 24 0x5 (by decide) count47 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count49 : Nat.count Nat.Prime (2*49+1) = 25 :=
  scan_sound 1 48 24 25 0x409 (by decide) count48 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count50 : Nat.count Nat.Prime (2*50+1) = 25 :=
  scan_sound 1 49 25 25 0x3 (by decide) count49 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count53 : Nat.count Nat.Prime (2*53+1) = 27 :=
  scan_sound 3 50 25 27 0xe0540a (by decide) count50 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count54 : Nat.count Nat.Prime (2*54+1) = 28 :=
  scan_sound 1 53 27 28 0x40a (by decide) count53 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count56 : Nat.count Nat.Prime (2*56+1) = 29 :=
  scan_sound 2 54 28 29 0x1c0a (by decide) count54 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count57 : Nat.count Nat.Prime (2*57+1) = 30 :=
  scan_sound 1 56 29 30 0x40a (by decide) count56 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count63 : Nat.count Nat.Prime (2*63+1) = 30 :=
  scan_sound 6 57 30 30 0x280301601c01805 (by decide) count57 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count64 : Nat.count Nat.Prime (2*64+1) = 31 :=
  scan_sound 1 63 30 31 0x40b (by decide) count63 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count65 : Nat.count Nat.Prime (2*65+1) = 31 :=
  scan_sound 1 64 31 31 0x3 (by decide) count64 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count67 : Nat.count Nat.Prime (2*67+1) = 32 :=
  scan_sound 2 65 31 32 0x3c0b (by decide) count65 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count68 : Nat.count Nat.Prime (2*68+1) = 32 :=
  scan_sound 1 67 32 32 0x3 (by decide) count67 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count71 : Nat.count Nat.Prime (2*71+1) = 34 :=
  scan_sound 3 68 32 34 0xe05c0b (by decide) count68 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count73 : Nat.count Nat.Prime (2*73+1) = 34 :=
  scan_sound 2 71 34 34 0x280b (by decide) count71 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count74 : Nat.count Nat.Prime (2*74+1) = 34 :=
  scan_sound 1 73 34 34 0x3 (by decide) count73 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count75 : Nat.count Nat.Prime (2*75+1) = 35 :=
  scan_sound 1 74 34 35 0x40c (by decide) count74 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count78 : Nat.count Nat.Prime (2*78+1) = 36 :=
  scan_sound 3 75 35 36 0x1401c0c (by decide) count75 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count79 : Nat.count Nat.Prime (2*79+1) = 37 :=
  scan_sound 1 78 36 37 0x40c (by decide) count78 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count83 : Nat.count Nat.Prime (2*83+1) = 38 :=
  scan_sound 4 79 37 38 0x703003803 (by decide) count79 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count86 : Nat.count Nat.Prime (2*86+1) = 39 :=
  scan_sound 3 83 38 39 0xc06c0c (by decide) count83 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count89 : Nat.count Nat.Prime (2*89+1) = 40 :=
  scan_sound 3 86 39 40 0xc02c0d (by decide) count86 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count90 : Nat.count Nat.Prime (2*90+1) = 41 :=
  scan_sound 1 89 40 41 0x40d (by decide) count89 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count96 : Nat.count Nat.Prime (2*96+1) = 43 :=
  scan_sound 6 90 41 43 0x20680301601401c0d (by decide) count90 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count99 : Nat.count Nat.Prime (2*99+1) = 45 :=
  scan_sound 3 96 43 45 0x103801c0d (by decide) count96 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count100 : Nat.count Nat.Prime (2*100+1) = 46 :=
  scan_sound 1 99 45 46 0x40e (by decide) count99 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count106 : Nat.count Nat.Prime (2*106+1) = 47 :=
  scan_sound 6 100 46 47 0x20700b00601403803 (by decide) count100 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count111 : Nat.count Nat.Prime (2*111+1) = 47 :=
  scan_sound 5 106 47 47 0xd00601c02803 (by decide) count106 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count113 : Nat.count Nat.Prime (2*113+1) = 48 :=
  scan_sound 2 111 47 48 0x1c0e (by decide) count111 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count114 : Nat.count Nat.Prime (2*114+1) = 49 :=
  scan_sound 1 113 48 49 0x40f (by decide) count113 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count116 : Nat.count Nat.Prime (2*116+1) = 50 :=
  scan_sound 2 114 49 50 0x1c0f (by decide) count114 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count123 : Nat.count Nat.Prime (2*123+1) = 53 :=
  scan_sound 7 116 50 53 0x1401c0f81e00c02c0f (by decide) count116 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count127 : Nat.count Nat.Prime (2*127+1) = 54 :=
  scan_sound 4 123 53 54 0x1703c0180d (by decide) count123 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count128 : Nat.count Nat.Prime (2*128+1) = 54 :=
  scan_sound 1 127 54 54 0x3 (by decide) count127 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count129 : Nat.count Nat.Prime (2*129+1) = 55 :=
  scan_sound 1 128 54 55 0x410 (by decide) count128 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count135 : Nat.count Nat.Prime (2*135+1) = 57 :=
  scan_sound 6 129 55 57 0x20800300b04001807 (by decide) count129 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count145 : Nat.count Nat.Prime (2*145+1) = 61 :=
  scan_sound 10 135 57 61 0x88070070420800382001401c10 (by decide) count135 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count146 : Nat.count Nat.Prime (2*146+1) = 61 :=
  scan_sound 1 145 61 61 0x3 (by decide) count145 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count149 : Nat.count Nat.Prime (2*149+1) = 62 :=
  scan_sound 3 146 61 62 0xc02c11 (by decide) count146 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count155 : Nat.count Nat.Prime (2*155+1) = 63 :=
  scan_sound 6 149 62 63 0x1c1100a00c0380d (by decide) count149 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count157 : Nat.count Nat.Prime (2*157+1) = 65 :=
  scan_sound 2 155 63 65 0x208c11 (by decide) count155 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count165 : Nat.count Nat.Prime (2*165+1) = 66 :=
  scan_sound 8 157 65 66 0xe00c0281100602e08803 (by decide) count157 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count169 : Nat.count Nat.Prime (2*169+1) = 68 :=
  scan_sound 4 165 66 68 0x82401401c12 (by decide) count165 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count173 : Nat.count Nat.Prime (2*173+1) = 68 :=
  scan_sound 4 169 68 68 0x601c05803 (by decide) count169 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count179 : Nat.count Nat.Prime (2*179+1) = 71 :=
  scan_sound 6 173 68 71 0x180582400e09412 (by decide) count173 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count191 : Nat.count Nat.Prime (2*191+1) = 75 :=
  scan_sound 12 179 71 75 0x704c0680382601c01c1300a00c09c12 (by decide) count179 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count192 : Nat.count Nat.Prime (2*192+1) = 76 :=
  scan_sound 1 191 75 76 0x413 (by decide) count191 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count193 : Nat.count Nat.Prime (2*193+1) = 76 :=
  scan_sound 1 192 76 76 0x5 (by decide) count192 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count199 : Nat.count Nat.Prime (2*199+1) = 78 :=
  scan_sound 6 193 76 78 0x20980500604609803 (by decide) count193 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count210 : Nat.count Nat.Prime (2*210+1) = 81 :=
  scan_sound 11 199 78 81 0x10500180500e00e0a00b0060360a003 (by decide) count199 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count221 : Nat.count Nat.Prime (2*221+1) = 85 :=
  scan_sound 11 210 81 85 0xe0a0130070520a00300e01401c14 (by decide) count210 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count223 : Nat.count Nat.Prime (2*223+1) = 86 :=
  scan_sound 2 221 85 86 0x2c15 (by decide) count221 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count224 : Nat.count Nat.Prime (2*224+1) = 86 :=
  scan_sound 1 223 86 86 0x3 (by decide) count223 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count233 : Nat.count Nat.Prime (2*233+1) = 90 :=
  scan_sound 9 224 86 90 0x382b05401c1500a00c05c15 (by decide) count224 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count245 : Nat.count Nat.Prime (2*245+1) = 93 :=
  scan_sound 12 233 90 93 0x70580280301b0540180501600c03c15 (by decide) count233 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count254 : Nat.count Nat.Prime (2*254+1) = 96 :=
  scan_sound 9 245 93 96 0x300b05801c1600e00c08c16 (by decide) count245 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count255 : Nat.count Nat.Prime (2*255+1) = 97 :=
  scan_sound 1 254 96 97 0x416 (by decide) count254 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count288 : Nat.count Nat.Prime (2*288+1) = 105 :=
  scan_sound 33 255 97 105 0x500705e0b80300b05c0180d82e00c0381300705c0280382e01c0180501a00c0b81100705a0b00301601401807 (by decide) count255 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count291 : Nat.count Nat.Prime (2*291+1) = 106 :=
  scan_sound 3 288 105 106 0x1c01c18 (by decide) count288 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count293 : Nat.count Nat.Prime (2*293+1) = 106 :=
  scan_sound 2 291 106 106 0x180b (by decide) count291 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count300 : Nat.count Nat.Prime (2*300+1) = 109 :=
  scan_sound 7 293 106 109 0x10600180583000c09c18 (by decide) count293 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count308 : Nat.count Nat.Prime (2*308+1) = 112 :=
  scan_sound 8 300 109 112 0x70600680383001401c18 (by decide) count300 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count311 : Nat.count Nat.Prime (2*311+1) = 114 :=
  scan_sound 3 308 112 114 0xe0c418 (by decide) count308 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count330 : Nat.count Nat.Prime (2*330+1) = 120 :=
  scan_sound 19 311 114 120 0x10640180583200c05c190070660c80300e01401c1902200c02807 (by decide) count311 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count331 : Nat.count Nat.Prime (2*331+1) = 121 :=
  scan_sound 1 330 120 121 0x419 (by decide) count330 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count336 : Nat.count Nat.Prime (2*336+1) = 121 :=
  scan_sound 5 331 121 121 0xb00605c02803 (by decide) count331 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count375 : Nat.count Nat.Prime (2*375+1) = 132 :=
  scan_sound 39 336 121 132 0x1c0180583600e0d80b00706c088038340140180783400c02817007068038030270680181100a00e0d00d0060160d00300f06801c19 (by decide) count336 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count383 : Nat.count Nat.Prime (2*383+1) = 135 :=
  scan_sound 8 375 132 135 0x601e0d80383601401c1b (by decide) count375 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count384 : Nat.count Nat.Prime (2*384+1) = 135 :=
  scan_sound 1 383 135 135 0xd (by decide) count383 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count385 : Nat.count Nat.Prime (2*385+1) = 136 :=
  scan_sound 1 384 135 136 0x41b (by decide) count384 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count438 : Nat.count Nat.Prime (2*438+1) = 150 :=
  scan_sound 53 385 136 150 0x50060340580300b07401c1d83a00e0e81700601c0280303b0700180500e00e0e41c0070720e00302601401c1c83800c0280b0060460e00301a01c01c1c00a00c058130060160d803 (by decide) count385 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count440 : Nat.count Nat.Prime (2*440+1) = 151 :=
  scan_sound 2 438 150 151 0x1c1d (by decide) count438 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count443 : Nat.count Nat.Prime (2*443+1) = 153 :=
  scan_sound 3 440 151 153 0xe0ec1d (by decide) count440 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count449 : Nat.count Nat.Prime (2*449+1) = 154 :=
  scan_sound 6 443 153 154 0x180502600c03c1d (by decide) count443 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count506 : Nat.count Nat.Prime (2*506+1) = 169 :=
  scan_sound 57 449 154 169 0x383e04c0181100e00e0f80500707c0b80300b07c0180b83e00c03c1f00707c0280303e01c0180583c00c06c1e00605e0f00383c0140180783c00c0280d0070780380301707801c1e00a00c0881d (by decide) count449 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count509 : Nat.count Nat.Prime (2*509+1) = 170 :=
  scan_sound 3 506 169 170 0xc02c1f (by decide) count506 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count581 : Nat.count Nat.Prime (2*581+1) = 191 :=
  scan_sound 72 509 170 191 0x604c068038430840181f00a00c038110060140580384201c01c2102600e1080500602e1080300b0840180784200e10c210070800280302e0340180503a00e1000b0070821000300e01401c2084000c02807007080088038410800180d00a00e0fc1f (by decide) count509 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count585 : Nat.count Nat.Prime (2*585+1) = 192 :=
  scan_sound 4 581 191 192 0xe00c02c22 (by decide) count581 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count586 : Nat.count Nat.Prime (2*586+1) = 193 :=
  scan_sound 1 585 192 193 0x422 (by decide) count585 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count599 : Nat.count Nat.Prime (2*599+1) = 196 :=
  scan_sound 13 586 193 196 0x300b0880181d84400c03c2200602c02803 (by decide) count586 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count600 : Nat.count Nat.Prime (2*600+1) = 196 :=
  scan_sound 1 599 196 196 0xb (by decide) count599 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count614 : Nat.count Nat.Prime (2*614+1) = 200 :=
  scan_sound 14 600 196 200 0x180584400c0bc220070880380302201401c22 (by decide) count600 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count617 : Nat.count Nat.Prime (2*617+1) = 202 :=
  scan_sound 3 614 200 202 0xe11c23 (by decide) count614 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count713 : Nat.count Nat.Prime (2*713+1) = 224 :=
  scan_sound 96 617 202 224 0x70940380301a0140181184a00c028170070940580300e0340181300a00e128070060161280304b0900181d84800c0b80500601c0980300a0440180d00e00c0f80b007090028038490900180501a00c03c240070921200384801401c2384600c02c2300708e1180302607c0180700a00c06c23006014038038460740180b02200e11805 (by decide) count617 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count744 : Nat.count Nat.Prime (2*744+1) = 236 :=
  scan_sound 31 713 224 236 0x109801c2684c00c038050070980680300a01c01c2603e00e13426007098028030170940180584a00e12c25 (by decide) count713 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count751 : Nat.count Nat.Prime (2*751+1) = 239 :=
  scan_sound 7 744 236 239 0x4e1300300b09801c26 (by decide) count744 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count847 : Nat.count Nat.Prime (2*847+1) = 264 :=
  scan_sound 96 751 239 264 0x85204c0180700a00c14817006014038038510a001c2801600e140050060340880300a07c0180b85000c0b8070070a0028038510a00180585000e1442800601e1400384e0140182500e00c02c2700709c0980301709c01c2700a00c03c270060161380384e01c01c2702e00c0e80500709c0580300b09c0180704a00c08c2600602c02803 (by decide) count751 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count866 : Nat.count Nat.Prime (2*866+1) = 269 :=
  scan_sound 19 847 264 269 0xc0380b0070a6148030220140181d85200c0280d0070a614803 (by decide) count847 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count877 : Nat.count Nat.Prime (2*877+1) = 273 :=
  scan_sound 11 866 269 273 0x10a40880385201401c2904a00c02c29 (by decide) count866 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count973 : Nat.count Nat.Prime (2*973+1) = 295 :=
  scan_sound 96 877 273 295 0xa0740180701a00e15c2b0060a40280302204c0180585600c0bc2b00602e1580300e0140181f85600c028070070ae158038570ac01c2b00a00e1580b006014088030570a80181300e00c058050070a80f80300b0a80181102e00c03c2a0060340280385401c0180501600e1542a0070a8068038540140180703a00c028290070a403803 (by decide) count877 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count1024 : Nat.count Nat.Prime (2*1024+1) = 309 :=
  scan_sound 51 973 295 309 0x5c0280301b0b40180502600e16c2d00601c1580385801401c2c00e00c02c2c0070b21600385802c01c2c00a00c03c2c0060161600301601c0180d04a00c098050070b216003 (by decide) count973 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count1120 : Nat.count Nat.Prime (2*1120+1) = 333 :=
  scan_sound 96 1024 309 333 0x85f0bc0180702e00c088050070bc0380300b0bc0182f85c00e1701f0060340280300e02c0180504a00e170070060a40680301601401c2e02200c02c2e00601c0980385d0b801c2e00a00e1742e0060140580301a07401c2d85a00c0380500602e1680300a01c01c2d85a00e16c2d00607c028030270b40180585a00c0e80b0070b403803 (by decide) count1024 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count1216 : Nat.count Nat.Prime (2*1216+1) = 360 :=
  scan_sound 96 1120 333 360 0x1601c0180586200c14c3100604e1880303a0140180786000c02c300070c0038038610c001c3000a00e180170060140880300f0c00180d86000e180050070c21800300b0c00181101a00c0b80b00601c028038610c00180500e00c05c2f0070bc0e80385e01401c2f05600c02c2f0070be1780303e01c0182500a00e1780d00601617803 (by decide) count1120 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count1229 : Nat.count Nat.Prime (2*1229+1) = 363 :=
  scan_sound 13 1216 360 363 0x300a02c0181f86200c03c310070c402803 (by decide) count1216 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count1325 : Nat.count Nat.Prime (2*1325+1) = 383 :=
  scan_sound 96 1229 363 383 0x70cc0280302601c0180586600c058250060ae198038660140180786600c0281300605c038038650c80180d00a00c0ec320060140f80300e0440180b01a00e190050070ca1900300b0c801c3205600c08c3200601c0280386402c0180500e00c068170070c8148030160140182f02600c0280d0060961880386201c01c3100a00c0bc31 (by decide) count1229 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count1421 : Nat.count Nat.Prime (2*1421+1) = 412 :=
  scan_sound 96 1325 383 412 0x60461a80386a04c0180b00a00c03c350060140e80306a01c01c3486800e1a0050070d21a00300a02c0180786800c178110070d00280301607c0180586800e1a0290060361a00300e01401c3486800c028070070d0058038690d001c3400a00c12c33006016198038670cc01c3300e00e198050070cc0880300b0cc01c3386600c0380b (by decide) count1325 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count1489 : Nat.count Nat.Prime (2*1489+1) = 429 :=
  scan_sound 68 1421 412 429 0x1a01401c3686c00c02c3600602e1b00386c0340180700a00c08c360060140380303b0d80182502e00e1b0050060a61a80300b0d40180d86a00c058070070d4028030570d40180501a00c0982f00601e1a80386a01401c3500e00c02c35 (by decide) count1421 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count1585 : Nat.count Nat.Prime (2*1585+1) = 449 :=
  scan_sound 96 1489 429 449 0x8710e001c3803a00c0380500605c1780300a01c0182b87000c0681f0060d40280386f0dc0180501600e1b80d006074038030260140180b86e00c02c370070dc0880300e09401c3700a00e1b8070060141580386e02c0181186e00e1b80500601c0680300b0d801c3600e00c0bc3600607c0280386d0d80180505200c0381d00604c05803 (by decide) count1489 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count1681 : Nat.count Nat.Prime (2*1681+1) = 474 :=
  scan_sound 96 1585 449 474 0x8730e40180500e00c08c390070e40680305e01401c3987200c02c390070e40f80387201c01c3900a00e1cc390060141280301604c0180702200c0e8050070e40380300a03401c3987200e1cc390060440280300e0a40180506a00e1c00700602e1c0038700140180d87000c02c3800601c0b80303f0e001c3800a00e1c00b00601409803 (by decide) count1585 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count1733 : Nat.count Nat.Prime (2*1733+1) = 485 :=
  scan_sound 52 1681 474 485 0x70ea1d0038740140180787400c0280b00604c038038740bc0181700a00c0580d0060161d00300f0e80182902600c158050070ea1d00300a0440181f01600e1d43a00601c02803 (by decide) count1681 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count1829 : Nat.count Nat.Prime (2*1829+1) = 510 :=
  scan_sound 96 1733 485 510 0x60140680305201c01c3c01600e1e0050070f00980300b0f00180787800e1e0170070f00280301a0ec0180587600c128110070ee1d80300e01401c3b05600c028070070ee1d8030160d401c3b00a00e1dc3b0060161d8038770ec0180d00e00e1d8050070ec0580300a07c01c3b01a00c03c3b00602c0280307601c0180502e00e1d43a (by decide) count1733 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count1925 : Nat.count Nat.Prime (2*1925+1) = 533 :=
  scan_sound 96 1829 510 533 0x70f80280302e02c0180587a00c0382b0070f61e8030160140182501a00c02c3d0060761e80387a0440180700a00c09c3d0060140380387b0f40183587a00c0680500602c0b80300a04c01c3d04a00e1e8070070f40280307b0f00180505e00e1e00b00601e1e00387801401c3c00e00c0281d0060361e0038790f00181300a00c03c3c (by decide) count1829 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count2021 : Nat.count Nat.Prime (2*2021+1) = 557 :=
  scan_sound 96 1925 533 557 0x601c0580304a07401c3f00a00e1fc3f0060161f8030270fc01c3f87e00c038050060361f80300a01c0181705200c0e80b0070f8028030220940180507600c05c3e0070f80380303e01401c3e87c00c02c3e0070fa1f00300f0f801c3e00a00c178070060140880387c0340180b87c00e1f00500601c1a80300b0f80181100e00e1f43e (by decide) count1925 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
private theorem count2048 : Nat.count Nat.Prime (2*2048+1) = 564 :=
  scan_sound 27 2021 557 564 0xe1fc3f0060f40280300f0fc0180587e00c068070060440f80387e01401c3f87e00c0280d (by decide) count2021 (by decide +kernel)

private theorem pi6 : piNat 6 = 3 :=
  (piPaper 6 (by decide)).trans count3

private theorem pi10 : piNat 10 = 4 :=
  (piPaper 10 (by decide)).trans count5

private theorem pi11 : piNat 11 = 5 :=
  (piPaper 11 (by decide)).trans count6

private theorem pi12 : piNat 12 = 5 :=
  (piPaper 12 (by decide)).trans count6

private theorem pi13 : piNat 13 = 6 :=
  (piPaper 13 (by decide)).trans count7

private theorem pi14 : piNat 14 = 6 :=
  (piPaper 14 (by decide)).trans count7

private theorem pi15 : piNat 15 = 6 :=
  (piPaper 15 (by decide)).trans count8

private theorem pi16 : piNat 16 = 6 :=
  (piPaper 16 (by decide)).trans count8

private theorem pi17 : piNat 17 = 7 :=
  (piPaper 17 (by decide)).trans count9

private theorem pi18 : piNat 18 = 7 :=
  (piPaper 18 (by decide)).trans count9

private theorem pi19 : piNat 19 = 8 :=
  (piPaper 19 (by decide)).trans count10

private theorem pi21 : piNat 21 = 8 :=
  (piPaper 21 (by decide)).trans count11

private theorem pi22 : piNat 22 = 8 :=
  (piPaper 22 (by decide)).trans count11

private theorem pi25 : piNat 25 = 9 :=
  (piPaper 25 (by decide)).trans count13

private theorem pi26 : piNat 26 = 9 :=
  (piPaper 26 (by decide)).trans count13

private theorem pi27 : piNat 27 = 9 :=
  (piPaper 27 (by decide)).trans count14

private theorem pi28 : piNat 28 = 9 :=
  (piPaper 28 (by decide)).trans count14

private theorem pi29 : piNat 29 = 10 :=
  (piPaper 29 (by decide)).trans count15

private theorem pi30 : piNat 30 = 10 :=
  (piPaper 30 (by decide)).trans count15

private theorem pi31 : piNat 31 = 11 :=
  (piPaper 31 (by decide)).trans count16

private theorem pi33 : piNat 33 = 11 :=
  (piPaper 33 (by decide)).trans count17

private theorem pi34 : piNat 34 = 11 :=
  (piPaper 34 (by decide)).trans count17

private theorem pi36 : piNat 36 = 11 :=
  (piPaper 36 (by decide)).trans count18

private theorem pi37 : piNat 37 = 12 :=
  (piPaper 37 (by decide)).trans count19

private theorem pi38 : piNat 38 = 12 :=
  (piPaper 38 (by decide)).trans count19

private theorem pi40 : piNat 40 = 12 :=
  (piPaper 40 (by decide)).trans count20

private theorem pi41 : piNat 41 = 13 :=
  (piPaper 41 (by decide)).trans count21

private theorem pi42 : piNat 42 = 13 :=
  (piPaper 42 (by decide)).trans count21

private theorem pi45 : piNat 45 = 14 :=
  (piPaper 45 (by decide)).trans count23

private theorem pi46 : piNat 46 = 14 :=
  (piPaper 46 (by decide)).trans count23

private theorem pi48 : piNat 48 = 15 :=
  (piPaper 48 (by decide)).trans count24

private theorem pi52 : piNat 52 = 15 :=
  (piPaper 52 (by decide)).trans count26

private theorem pi53 : piNat 53 = 16 :=
  (piPaper 53 (by decide)).trans count27

private theorem pi54 : piNat 54 = 16 :=
  (piPaper 54 (by decide)).trans count27

private theorem pi57 : piNat 57 = 16 :=
  (piPaper 57 (by decide)).trans count29

private theorem pi58 : piNat 58 = 16 :=
  (piPaper 58 (by decide)).trans count29

private theorem pi60 : piNat 60 = 17 :=
  (piPaper 60 (by decide)).trans count30

private theorem pi61 : piNat 61 = 18 :=
  (piPaper 61 (by decide)).trans count31

private theorem pi62 : piNat 62 = 18 :=
  (piPaper 62 (by decide)).trans count31

private theorem pi63 : piNat 63 = 18 :=
  (piPaper 63 (by decide)).trans count32

private theorem pi66 : piNat 66 = 18 :=
  (piPaper 66 (by decide)).trans count33

private theorem pi70 : piNat 70 = 19 :=
  (piPaper 70 (by decide)).trans count35

private theorem pi72 : piNat 72 = 20 :=
  (piPaper 72 (by decide)).trans count36

private theorem pi73 : piNat 73 = 21 :=
  (piPaper 73 (by decide)).trans count37

private theorem pi74 : piNat 74 = 21 :=
  (piPaper 74 (by decide)).trans count37

private theorem pi76 : piNat 76 = 21 :=
  (piPaper 76 (by decide)).trans count38

private theorem pi78 : piNat 78 = 21 :=
  (piPaper 78 (by decide)).trans count39

private theorem pi82 : piNat 82 = 22 :=
  (piPaper 82 (by decide)).trans count41

private theorem pi85 : piNat 85 = 23 :=
  (piPaper 85 (by decide)).trans count43

private theorem pi86 : piNat 86 = 23 :=
  (piPaper 86 (by decide)).trans count43

private theorem pi88 : piNat 88 = 23 :=
  (piPaper 88 (by decide)).trans count44

private theorem pi91 : piNat 91 = 24 :=
  (piPaper 91 (by decide)).trans count46

private theorem pi93 : piNat 93 = 24 :=
  (piPaper 93 (by decide)).trans count47

private theorem pi94 : piNat 94 = 24 :=
  (piPaper 94 (by decide)).trans count47

private theorem pi96 : piNat 96 = 24 :=
  (piPaper 96 (by decide)).trans count48

private theorem pi97 : piNat 97 = 25 :=
  (piPaper 97 (by decide)).trans count49

private theorem pi99 : piNat 99 = 25 :=
  (piPaper 99 (by decide)).trans count50

private theorem pi106 : piNat 106 = 27 :=
  (piPaper 106 (by decide)).trans count53

private theorem pi107 : piNat 107 = 28 :=
  (piPaper 107 (by decide)).trans count54

private theorem pi112 : piNat 112 = 29 :=
  (piPaper 112 (by decide)).trans count56

private theorem pi113 : piNat 113 = 30 :=
  (piPaper 113 (by decide)).trans count57

private theorem pi126 : piNat 126 = 30 :=
  (piPaper 126 (by decide)).trans count63

private theorem pi127 : piNat 127 = 31 :=
  (piPaper 127 (by decide)).trans count64

private theorem pi128 : piNat 128 = 31 :=
  (piPaper 128 (by decide)).trans count64

private theorem pi130 : piNat 130 = 31 :=
  (piPaper 130 (by decide)).trans count65

private theorem pi133 : piNat 133 = 32 :=
  (piPaper 133 (by decide)).trans count67

private theorem pi134 : piNat 134 = 32 :=
  (piPaper 134 (by decide)).trans count67

private theorem pi136 : piNat 136 = 32 :=
  (piPaper 136 (by decide)).trans count68

private theorem pi141 : piNat 141 = 34 :=
  (piPaper 141 (by decide)).trans count71

private theorem pi142 : piNat 142 = 34 :=
  (piPaper 142 (by decide)).trans count71

private theorem pi145 : piNat 145 = 34 :=
  (piPaper 145 (by decide)).trans count73

private theorem pi146 : piNat 146 = 34 :=
  (piPaper 146 (by decide)).trans count73

private theorem pi148 : piNat 148 = 34 :=
  (piPaper 148 (by decide)).trans count74

private theorem pi150 : piNat 150 = 35 :=
  (piPaper 150 (by decide)).trans count75

private theorem pi156 : piNat 156 = 36 :=
  (piPaper 156 (by decide)).trans count78

private theorem pi157 : piNat 157 = 37 :=
  (piPaper 157 (by decide)).trans count79

private theorem pi158 : piNat 158 = 37 :=
  (piPaper 158 (by decide)).trans count79

private theorem pi165 : piNat 165 = 38 :=
  (piPaper 165 (by decide)).trans count83

private theorem pi166 : piNat 166 = 38 :=
  (piPaper 166 (by decide)).trans count83

private theorem pi172 : piNat 172 = 39 :=
  (piPaper 172 (by decide)).trans count86

private theorem pi177 : piNat 177 = 40 :=
  (piPaper 177 (by decide)).trans count89

private theorem pi178 : piNat 178 = 40 :=
  (piPaper 178 (by decide)).trans count89

private theorem pi180 : piNat 180 = 41 :=
  (piPaper 180 (by decide)).trans count90

private theorem pi191 : piNat 191 = 43 :=
  (piPaper 191 (by decide)).trans count96

private theorem pi198 : piNat 198 = 45 :=
  (piPaper 198 (by decide)).trans count99

private theorem pi199 : piNat 199 = 46 :=
  (piPaper 199 (by decide)).trans count100

private theorem pi211 : piNat 211 = 47 :=
  (piPaper 211 (by decide)).trans count106

private theorem pi222 : piNat 222 = 47 :=
  (piPaper 222 (by decide)).trans count111

private theorem pi225 : piNat 225 = 48 :=
  (piPaper 225 (by decide)).trans count113

private theorem pi226 : piNat 226 = 48 :=
  (piPaper 226 (by decide)).trans count113

private theorem pi227 : piNat 227 = 49 :=
  (piPaper 227 (by decide)).trans count114

private theorem pi232 : piNat 232 = 50 :=
  (piPaper 232 (by decide)).trans count116

private theorem pi246 : piNat 246 = 53 :=
  (piPaper 246 (by decide)).trans count123

private theorem pi253 : piNat 253 = 54 :=
  (piPaper 253 (by decide)).trans count127

private theorem pi254 : piNat 254 = 54 :=
  (piPaper 254 (by decide)).trans count127

private theorem pi256 : piNat 256 = 54 :=
  (piPaper 256 (by decide)).trans count128

private theorem pi257 : piNat 257 = 55 :=
  (piPaper 257 (by decide)).trans count129

private theorem pi270 : piNat 270 = 57 :=
  (piPaper 270 (by decide)).trans count135

private theorem pi289 : piNat 289 = 61 :=
  (piPaper 289 (by decide)).trans count145

private theorem pi292 : piNat 292 = 61 :=
  (piPaper 292 (by decide)).trans count146

private theorem pi297 : piNat 297 = 62 :=
  (piPaper 297 (by decide)).trans count149

private theorem pi298 : piNat 298 = 62 :=
  (piPaper 298 (by decide)).trans count149

private theorem pi310 : piNat 310 = 63 :=
  (piPaper 310 (by decide)).trans count155

private theorem pi313 : piNat 313 = 65 :=
  (piPaper 313 (by decide)).trans count157

private theorem pi314 : piNat 314 = 65 :=
  (piPaper 314 (by decide)).trans count157

private theorem pi330 : piNat 330 = 66 :=
  (piPaper 330 (by decide)).trans count165

private theorem pi337 : piNat 337 = 68 :=
  (piPaper 337 (by decide)).trans count169

private theorem pi345 : piNat 345 = 68 :=
  (piPaper 345 (by decide)).trans count173

private theorem pi346 : piNat 346 = 68 :=
  (piPaper 346 (by decide)).trans count173

private theorem pi358 : piNat 358 = 71 :=
  (piPaper 358 (by decide)).trans count179

private theorem pi382 : piNat 382 = 75 :=
  (piPaper 382 (by decide)).trans count191

private theorem pi383 : piNat 383 = 76 :=
  (piPaper 383 (by decide)).trans count192

private theorem pi384 : piNat 384 = 76 :=
  (piPaper 384 (by decide)).trans count192

private theorem pi385 : piNat 385 = 76 :=
  (piPaper 385 (by decide)).trans count193

private theorem pi397 : piNat 397 = 78 :=
  (piPaper 397 (by decide)).trans count199

private theorem pi398 : piNat 398 = 78 :=
  (piPaper 398 (by decide)).trans count199

private theorem pi420 : piNat 420 = 81 :=
  (piPaper 420 (by decide)).trans count210

private theorem pi441 : piNat 441 = 85 :=
  (piPaper 441 (by decide)).trans count221

private theorem pi442 : piNat 442 = 85 :=
  (piPaper 442 (by decide)).trans count221

private theorem pi445 : piNat 445 = 86 :=
  (piPaper 445 (by decide)).trans count223

private theorem pi446 : piNat 446 = 86 :=
  (piPaper 446 (by decide)).trans count223

private theorem pi448 : piNat 448 = 86 :=
  (piPaper 448 (by decide)).trans count224

private theorem pi465 : piNat 465 = 90 :=
  (piPaper 465 (by decide)).trans count233

private theorem pi466 : piNat 466 = 90 :=
  (piPaper 466 (by decide)).trans count233

private theorem pi490 : piNat 490 = 93 :=
  (piPaper 490 (by decide)).trans count245

private theorem pi507 : piNat 507 = 96 :=
  (piPaper 507 (by decide)).trans count254

private theorem pi508 : piNat 508 = 96 :=
  (piPaper 508 (by decide)).trans count254

private theorem pi509 : piNat 509 = 97 :=
  (piPaper 509 (by decide)).trans count255

private theorem pi576 : piNat 576 = 105 :=
  (piPaper 576 (by decide)).trans count288

private theorem pi582 : piNat 582 = 106 :=
  (piPaper 582 (by decide)).trans count291

private theorem pi585 : piNat 585 = 106 :=
  (piPaper 585 (by decide)).trans count293

private theorem pi586 : piNat 586 = 106 :=
  (piPaper 586 (by decide)).trans count293

private theorem pi599 : piNat 599 = 109 :=
  (piPaper 599 (by decide)).trans count300

private theorem pi616 : piNat 616 = 112 :=
  (piPaper 616 (by decide)).trans count308

private theorem pi621 : piNat 621 = 114 :=
  (piPaper 621 (by decide)).trans count311

private theorem pi622 : piNat 622 = 114 :=
  (piPaper 622 (by decide)).trans count311

private theorem pi660 : piNat 660 = 120 :=
  (piPaper 660 (by decide)).trans count330

private theorem pi661 : piNat 661 = 121 :=
  (piPaper 661 (by decide)).trans count331

private theorem pi672 : piNat 672 = 121 :=
  (piPaper 672 (by decide)).trans count336

private theorem pi750 : piNat 750 = 132 :=
  (piPaper 750 (by decide)).trans count375

private theorem pi765 : piNat 765 = 135 :=
  (piPaper 765 (by decide)).trans count383

private theorem pi766 : piNat 766 = 135 :=
  (piPaper 766 (by decide)).trans count383

private theorem pi768 : piNat 768 = 135 :=
  (piPaper 768 (by decide)).trans count384

private theorem pi769 : piNat 769 = 136 :=
  (piPaper 769 (by decide)).trans count385

private theorem pi876 : piNat 876 = 150 :=
  (piPaper 876 (by decide)).trans count438

private theorem pi880 : piNat 880 = 151 :=
  (piPaper 880 (by decide)).trans count440

private theorem pi885 : piNat 885 = 153 :=
  (piPaper 885 (by decide)).trans count443

private theorem pi886 : piNat 886 = 153 :=
  (piPaper 886 (by decide)).trans count443

private theorem pi897 : piNat 897 = 154 :=
  (piPaper 897 (by decide)).trans count449

private theorem pi898 : piNat 898 = 154 :=
  (piPaper 898 (by decide)).trans count449

private theorem pi1012 : piNat 1012 = 169 :=
  (piPaper 1012 (by decide)).trans count506

private theorem pi1017 : piNat 1017 = 170 :=
  (piPaper 1017 (by decide)).trans count509

private theorem pi1018 : piNat 1018 = 170 :=
  (piPaper 1018 (by decide)).trans count509

private theorem pi1162 : piNat 1162 = 191 :=
  (piPaper 1162 (by decide)).trans count581

private theorem pi1170 : piNat 1170 = 192 :=
  (piPaper 1170 (by decide)).trans count585

private theorem pi1171 : piNat 1171 = 193 :=
  (piPaper 1171 (by decide)).trans count586

private theorem pi1198 : piNat 1198 = 196 :=
  (piPaper 1198 (by decide)).trans count599

private theorem pi1199 : piNat 1199 = 196 :=
  (piPaper 1199 (by decide)).trans count600

private theorem pi1228 : piNat 1228 = 200 :=
  (piPaper 1228 (by decide)).trans count614

private theorem pi1233 : piNat 1233 = 202 :=
  (piPaper 1233 (by decide)).trans count617

private theorem pi1234 : piNat 1234 = 202 :=
  (piPaper 1234 (by decide)).trans count617

private theorem pi1488 : piNat 1488 = 236 :=
  (piPaper 1488 (by decide)).trans count744

private theorem pi1501 : piNat 1501 = 239 :=
  (piPaper 1501 (by decide)).trans count751

private theorem pi1502 : piNat 1502 = 239 :=
  (piPaper 1502 (by decide)).trans count751

private theorem pi1732 : piNat 1732 = 269 :=
  (piPaper 1732 (by decide)).trans count866

private theorem pi1753 : piNat 1753 = 273 :=
  (piPaper 1753 (by decide)).trans count877

private theorem pi1754 : piNat 1754 = 273 :=
  (piPaper 1754 (by decide)).trans count877

private theorem pi2047 : piNat 2047 = 309 :=
  (piPaper 2047 (by decide)).trans count1024

private theorem pi2457 : piNat 2457 = 363 :=
  (piPaper 2457 (by decide)).trans count1229

private theorem pi2458 : piNat 2458 = 363 :=
  (piPaper 2458 (by decide)).trans count1229

private theorem pi2977 : piNat 2977 = 429 :=
  (piPaper 2977 (by decide)).trans count1489

private theorem pi2978 : piNat 2978 = 429 :=
  (piPaper 2978 (by decide)).trans count1489

private theorem pi3465 : piNat 3465 = 485 :=
  (piPaper 3465 (by decide)).trans count1733

private theorem pi3466 : piNat 3466 = 485 :=
  (piPaper 3466 (by decide)).trans count1733

private theorem pi4095 : piNat 4095 = 564 :=
  (piPaper 4095 (by decide)).trans count2048

private theorem finite_double (m : ℕ) (hlo : 11 ≤ m) (hhi : m ≤ 599) :
    piNat (2*m) < 2 * piNat m := by
  by_cases h111 : m ≤ 111
  · by_cases h39 : m ≤ 39
    · by_cases h18 : m ≤ 18
      · by_cases h14 : m ≤ 14
        · have hlo : piNat 11 ≤ piNat m := piMono (by omega)
          have hhi : piNat (2*m) ≤ piNat 28 := piMono (by omega)
          rw [pi11] at hlo
          rw [pi28] at hhi
          omega
        · have hlo : piNat 15 ≤ piNat m := piMono (by omega)
          have hhi : piNat (2*m) ≤ piNat 36 := piMono (by omega)
          rw [pi15] at hlo
          rw [pi36] at hhi
          omega
      · by_cases h26 : m ≤ 26
        · have hlo : piNat 19 ≤ piNat m := piMono (by omega)
          have hhi : piNat (2*m) ≤ piNat 52 := piMono (by omega)
          rw [pi19] at hlo
          rw [pi52] at hhi
          omega
        · by_cases h30 : m ≤ 30
          · have hlo : piNat 27 ≤ piNat m := piMono (by omega)
            have hhi : piNat (2*m) ≤ piNat 60 := piMono (by omega)
            rw [pi27] at hlo
            rw [pi60] at hhi
            omega
          · have hlo : piNat 31 ≤ piNat m := piMono (by omega)
            have hhi : piNat (2*m) ≤ piNat 78 := piMono (by omega)
            rw [pi31] at hlo
            rw [pi78] at hhi
            omega
    · by_cases h65 : m ≤ 65
      · by_cases h44 : m ≤ 44
        · have hlo : piNat 40 ≤ piNat m := piMono (by omega)
          have hhi : piNat (2*m) ≤ piNat 88 := piMono (by omega)
          rw [pi40] at hlo
          rw [pi88] at hhi
          omega
        · by_cases h53 : m ≤ 53
          · have hlo : piNat 45 ≤ piNat m := piMono (by omega)
            have hhi : piNat (2*m) ≤ piNat 106 := piMono (by omega)
            rw [pi45] at hlo
            rw [pi106] at hhi
            omega
          · have hlo : piNat 54 ≤ piNat m := piMono (by omega)
            have hhi : piNat (2*m) ≤ piNat 130 := piMono (by omega)
            rw [pi54] at hlo
            rw [pi130] at hhi
            omega
      · by_cases h75 : m ≤ 75
        · have hlo : piNat 66 ≤ piNat m := piMono (by omega)
          have hhi : piNat (2*m) ≤ piNat 150 := piMono (by omega)
          rw [pi66] at hlo
          rw [pi150] at hhi
          omega
        · by_cases h90 : m ≤ 90
          · have hlo : piNat 76 ≤ piNat m := piMono (by omega)
            have hhi : piNat (2*m) ≤ piNat 180 := piMono (by omega)
            rw [pi76] at hlo
            rw [pi180] at hhi
            omega
          · have hlo : piNat 91 ≤ piNat m := piMono (by omega)
            have hhi : piNat (2*m) ≤ piNat 222 := piMono (by omega)
            rw [pi91] at hlo
            rw [pi222] at hhi
            omega
  · by_cases h288 : m ≤ 288
    · by_cases h179 : m ≤ 179
      · by_cases h135 : m ≤ 135
        · have hlo : piNat 112 ≤ piNat m := piMono (by omega)
          have hhi : piNat (2*m) ≤ piNat 270 := piMono (by omega)
          rw [pi112] at hlo
          rw [pi270] at hhi
          omega
        · by_cases h155 : m ≤ 155
          · have hlo : piNat 136 ≤ piNat m := piMono (by omega)
            have hhi : piNat (2*m) ≤ piNat 310 := piMono (by omega)
            rw [pi136] at hlo
            rw [pi310] at hhi
            omega
          · have hlo : piNat 156 ≤ piNat m := piMono (by omega)
            have hhi : piNat (2*m) ≤ piNat 358 := piMono (by omega)
            rw [pi156] at hlo
            rw [pi358] at hhi
            omega
      · by_cases h210 : m ≤ 210
        · have hlo : piNat 180 ≤ piNat m := piMono (by omega)
          have hhi : piNat (2*m) ≤ piNat 420 := piMono (by omega)
          rw [pi180] at hlo
          rw [pi420] at hhi
          omega
        · by_cases h245 : m ≤ 245
          · have hlo : piNat 211 ≤ piNat m := piMono (by omega)
            have hhi : piNat (2*m) ≤ piNat 490 := piMono (by omega)
            rw [pi211] at hlo
            rw [pi490] at hhi
            omega
          · have hlo : piNat 246 ≤ piNat m := piMono (by omega)
            have hhi : piNat (2*m) ≤ piNat 576 := piMono (by omega)
            rw [pi246] at hlo
            rw [pi576] at hhi
            omega
    · by_cases h440 : m ≤ 440
      · by_cases h336 : m ≤ 336
        · have hlo : piNat 289 ≤ piNat m := piMono (by omega)
          have hhi : piNat (2*m) ≤ piNat 672 := piMono (by omega)
          rw [pi289] at hlo
          rw [pi672] at hhi
          omega
        · by_cases h384 : m ≤ 384
          · have hlo : piNat 337 ≤ piNat m := piMono (by omega)
            have hhi : piNat (2*m) ≤ piNat 768 := piMono (by omega)
            rw [pi337] at hlo
            rw [pi768] at hhi
            omega
          · have hlo : piNat 385 ≤ piNat m := piMono (by omega)
            have hhi : piNat (2*m) ≤ piNat 880 := piMono (by omega)
            rw [pi385] at hlo
            rw [pi880] at hhi
            omega
      · by_cases h506 : m ≤ 506
        · have hlo : piNat 441 ≤ piNat m := piMono (by omega)
          have hhi : piNat (2*m) ≤ piNat 1012 := piMono (by omega)
          rw [pi441] at hlo
          rw [pi1012] at hhi
          omega
        · by_cases h581 : m ≤ 581
          · have hlo : piNat 507 ≤ piNat m := piMono (by omega)
            have hhi : piNat (2*m) ≤ piNat 1162 := piMono (by omega)
            rw [pi507] at hlo
            rw [pi1162] at hhi
            omega
          · have hlo : piNat 582 ≤ piNat m := piMono (by omega)
            have hhi : piNat (2*m) ≤ piNat 1198 := piMono (by omega)
            rw [pi582] at hlo
            rw [pi1198] at hhi
            omega


private theorem finite_third (m : ℕ) (hlo : 41 ≤ m) (hhi : m ≤ 1199) :
    piNat m ≤ 3 * shortPrimeCount m := by
  by_cases h226 : m ≤ 226
  · by_cases h96 : m ≤ 96
    · by_cases h61 : m ≤ 61
      · by_cases h45 : m ≤ 45
        · have h := shortBlock (m := m) (lo := 41) (hi := 45) (by omega) (by omega) pi41 pi22
          have hhi : piNat m ≤ piNat 45 := piMono (by omega)
          rw [pi45] at hhi
          omega
        · by_cases h52 : m ≤ 52
          · have h := shortBlock (m := m) (lo := 46) (hi := 52) (by omega) (by omega) pi46 pi26
            have hhi : piNat m ≤ piNat 52 := piMono (by omega)
            rw [pi52] at hhi
            omega
          · have h := shortBlock (m := m) (lo := 53) (hi := 61) (by omega) (by omega) pi53 pi30
            have hhi : piNat m ≤ piNat 61 := piMono (by omega)
            rw [pi61] at hhi
            omega
      · by_cases h73 : m ≤ 73
        · have h := shortBlock (m := m) (lo := 62) (hi := 73) (by omega) (by omega) pi62 pi36
          have hhi : piNat m ≤ piNat 73 := piMono (by omega)
          rw [pi73] at hhi
          omega
        · by_cases h85 : m ≤ 85
          · have h := shortBlock (m := m) (lo := 74) (hi := 85) (by omega) (by omega) pi74 pi42
            have hhi : piNat m ≤ piNat 85 := piMono (by omega)
            rw [pi85] at hhi
            omega
          · have h := shortBlock (m := m) (lo := 86) (hi := 96) (by omega) (by omega) pi86 pi48
            have hhi : piNat m ≤ piNat 96 := piMono (by omega)
            rw [pi96] at hhi
            omega
    · by_cases h141 : m ≤ 141
      · by_cases h106 : m ≤ 106
        · have h := shortBlock (m := m) (lo := 97) (hi := 106) (by omega) (by omega) pi97 pi53
          have hhi : piNat m ≤ piNat 106 := piMono (by omega)
          rw [pi106] at hhi
          omega
        · by_cases h126 : m ≤ 126
          · have h := shortBlock (m := m) (lo := 107) (hi := 126) (by omega) (by omega) pi107 pi63
            have hhi : piNat m ≤ piNat 126 := piMono (by omega)
            rw [pi126] at hhi
            omega
          · have h := shortBlock (m := m) (lo := 127) (hi := 141) (by omega) (by omega) pi127 pi70
            have hhi : piNat m ≤ piNat 141 := piMono (by omega)
            rw [pi141] at hhi
            omega
      · by_cases h177 : m ≤ 177
        · by_cases h157 : m ≤ 157
          · have h := shortBlock (m := m) (lo := 142) (hi := 157) (by omega) (by omega) pi142 pi78
            have hhi : piNat m ≤ piNat 157 := piMono (by omega)
            rw [pi157] at hhi
            omega
          · have h := shortBlock (m := m) (lo := 158) (hi := 177) (by omega) (by omega) pi158 pi88
            have hhi : piNat m ≤ piNat 177 := piMono (by omega)
            rw [pi177] at hhi
            omega
        · by_cases h198 : m ≤ 198
          · have h := shortBlock (m := m) (lo := 178) (hi := 198) (by omega) (by omega) pi178 pi99
            have hhi : piNat m ≤ piNat 198 := piMono (by omega)
            rw [pi198] at hhi
            omega
          · have h := shortBlock (m := m) (lo := 199) (hi := 226) (by omega) (by omega) pi199 pi113
            have hhi : piNat m ≤ piNat 226 := piMono (by omega)
            rw [pi226] at hhi
            omega
  · by_cases h508 : m ≤ 508
    · by_cases h345 : m ≤ 345
      · by_cases h256 : m ≤ 256
        · have h := shortBlock (m := m) (lo := 227) (hi := 256) (by omega) (by omega) pi227 pi128
          have hhi : piNat m ≤ piNat 256 := piMono (by omega)
          rw [pi256] at hhi
          omega
        · by_cases h297 : m ≤ 297
          · have h := shortBlock (m := m) (lo := 257) (hi := 297) (by omega) (by omega) pi257 pi148
            have hhi : piNat m ≤ piNat 297 := piMono (by omega)
            rw [pi297] at hhi
            omega
          · have h := shortBlock (m := m) (lo := 298) (hi := 345) (by omega) (by omega) pi298 pi172
            have hhi : piNat m ≤ piNat 345 := piMono (by omega)
            rw [pi345] at hhi
            omega
      · by_cases h382 : m ≤ 382
        · have h := shortBlock (m := m) (lo := 346) (hi := 382) (by omega) (by omega) pi346 pi191
          have hhi : piNat m ≤ piNat 382 := piMono (by omega)
          rw [pi382] at hhi
          omega
        · by_cases h445 : m ≤ 445
          · have h := shortBlock (m := m) (lo := 383) (hi := 445) (by omega) (by omega) pi383 pi222
            have hhi : piNat m ≤ piNat 445 := piMono (by omega)
            rw [pi445] at hhi
            omega
          · have h := shortBlock (m := m) (lo := 446) (hi := 508) (by omega) (by omega) pi446 pi254
            have hhi : piNat m ≤ piNat 508 := piMono (by omega)
            rw [pi508] at hhi
            omega
    · by_cases h768 : m ≤ 768
      · by_cases h585 : m ≤ 585
        · have h := shortBlock (m := m) (lo := 509) (hi := 585) (by omega) (by omega) pi509 pi292
          have hhi : piNat m ≤ piNat 585 := piMono (by omega)
          rw [pi585] at hhi
          omega
        · by_cases h660 : m ≤ 660
          · have h := shortBlock (m := m) (lo := 586) (hi := 660) (by omega) (by omega) pi586 pi330
            have hhi : piNat m ≤ piNat 660 := piMono (by omega)
            rw [pi660] at hhi
            omega
          · have h := shortBlock (m := m) (lo := 661) (hi := 768) (by omega) (by omega) pi661 pi384
            have hhi : piNat m ≤ piNat 768 := piMono (by omega)
            rw [pi768] at hhi
            omega
      · by_cases h1017 : m ≤ 1017
        · by_cases h885 : m ≤ 885
          · have h := shortBlock (m := m) (lo := 769) (hi := 885) (by omega) (by omega) pi769 pi442
            have hhi : piNat m ≤ piNat 885 := piMono (by omega)
            rw [pi885] at hhi
            omega
          · have h := shortBlock (m := m) (lo := 886) (hi := 1017) (by omega) (by omega) pi886 pi508
            have hhi : piNat m ≤ piNat 1017 := piMono (by omega)
            rw [pi1017] at hhi
            omega
        · by_cases h1170 : m ≤ 1170
          · have h := shortBlock (m := m) (lo := 1018) (hi := 1170) (by omega) (by omega) pi1018 pi585
            have hhi : piNat m ≤ piNat 1170 := piMono (by omega)
            rw [pi1170] at hhi
            omega
          · have h := shortBlock (m := m) (lo := 1171) (hi := 1199) (by omega) (by omega) pi1171 pi599
            have hhi : piNat m ≤ piNat 1199 := piMono (by omega)
            rw [pi1199] at hhi
            omega


private theorem finite_short2 (m : ℕ) (hlo : 11 ≤ m) (hhi : m ≤ 4095) :
    2 ≤ shortPrimeCount m := by
  by_cases h93 : m ≤ 93
  · by_cases h21 : m ≤ 21
    · by_cases h13 : m ≤ 13
      · have h := shortBlock (m := m) (lo := 11) (hi := 13) (by omega) (by omega) pi11 pi6
        omega
      · have h := shortBlock (m := m) (lo := 14) (hi := 21) (by omega) (by omega) pi14 pi10
        omega
    · by_cases h33 : m ≤ 33
      · have h := shortBlock (m := m) (lo := 22) (hi := 33) (by omega) (by omega) pi22 pi16
        omega
      · by_cases h57 : m ≤ 57
        · have h := shortBlock (m := m) (lo := 34) (hi := 57) (by omega) (by omega) pi34 pi28
          omega
        · have h := shortBlock (m := m) (lo := 58) (hi := 93) (by omega) (by omega) pi58 pi46
          omega
  · by_cases h621 : m ≤ 621
    · by_cases h165 : m ≤ 165
      · have h := shortBlock (m := m) (lo := 94) (hi := 165) (by omega) (by omega) pi94 pi82
        omega
      · by_cases h313 : m ≤ 313
        · have h := shortBlock (m := m) (lo := 166) (hi := 313) (by omega) (by omega) pi166 pi156
          omega
        · have h := shortBlock (m := m) (lo := 314) (hi := 621) (by omega) (by omega) pi314 pi310
          omega
    · by_cases h1233 : m ≤ 1233
      · have h := shortBlock (m := m) (lo := 622) (hi := 1233) (by omega) (by omega) pi622 pi616
        omega
      · by_cases h2457 : m ≤ 2457
        · have h := shortBlock (m := m) (lo := 1234) (hi := 2457) (by omega) (by omega) pi1234 pi1228
          omega
        · have h := shortBlock (m := m) (lo := 2458) (hi := 4095) (by omega) (by omega) pi2458 pi2047
          omega


private theorem finite_short3 (m : ℕ) (hlo : 17 ≤ m) (hhi : m ≤ 4095) :
    3 ≤ shortPrimeCount m := by
  by_cases h133 : m ≤ 133
  · by_cases h33 : m ≤ 33
    · by_cases h21 : m ≤ 21
      · have h := shortBlock (m := m) (lo := 17) (hi := 21) (by omega) (by omega) pi17 pi10
        omega
      · by_cases h25 : m ≤ 25
        · have h := shortBlock (m := m) (lo := 22) (hi := 25) (by omega) (by omega) pi22 pi12
          omega
        · have h := shortBlock (m := m) (lo := 26) (hi := 33) (by omega) (by omega) pi26 pi16
          omega
    · by_cases h45 : m ≤ 45
      · have h := shortBlock (m := m) (lo := 34) (hi := 45) (by omega) (by omega) pi34 pi22
        omega
      · by_cases h73 : m ≤ 73
        · have h := shortBlock (m := m) (lo := 46) (hi := 73) (by omega) (by omega) pi46 pi36
          omega
        · have h := shortBlock (m := m) (lo := 74) (hi := 133) (by omega) (by omega) pi74 pi66
          omega
  · by_cases h765 : m ≤ 765
    · by_cases h225 : m ≤ 225
      · have h := shortBlock (m := m) (lo := 134) (hi := 225) (by omega) (by omega) pi134 pi112
        omega
      · by_cases h397 : m ≤ 397
        · have h := shortBlock (m := m) (lo := 226) (hi := 397) (by omega) (by omega) pi226 pi198
          omega
        · have h := shortBlock (m := m) (lo := 398) (hi := 765) (by omega) (by omega) pi398 pi382
          omega
    · by_cases h1501 : m ≤ 1501
      · have h := shortBlock (m := m) (lo := 766) (hi := 1501) (by omega) (by omega) pi766 pi750
        omega
      · by_cases h2977 : m ≤ 2977
        · have h := shortBlock (m := m) (lo := 1502) (hi := 2977) (by omega) (by omega) pi1502 pi1488
          omega
        · have h := shortBlock (m := m) (lo := 2978) (hi := 4095) (by omega) (by omega) pi2978 pi2047
          omega


private theorem finite_short4 (m : ℕ) (hlo : 29 ≤ m) (hhi : m ≤ 4095) :
    4 ≤ shortPrimeCount m := by
  by_cases h145 : m ≤ 145
  · by_cases h45 : m ≤ 45
    · by_cases h33 : m ≤ 33
      · have h := shortBlock (m := m) (lo := 29) (hi := 33) (by omega) (by omega) pi29 pi16
        omega
      · by_cases h37 : m ≤ 37
        · have h := shortBlock (m := m) (lo := 34) (hi := 37) (by omega) (by omega) pi34 pi18
          omega
        · have h := shortBlock (m := m) (lo := 38) (hi := 45) (by omega) (by omega) pi38 pi22
          omega
    · by_cases h61 : m ≤ 61
      · have h := shortBlock (m := m) (lo := 46) (hi := 61) (by omega) (by omega) pi46 pi30
        omega
      · by_cases h93 : m ≤ 93
        · have h := shortBlock (m := m) (lo := 62) (hi := 93) (by omega) (by omega) pi62 pi46
          omega
        · have h := shortBlock (m := m) (lo := 94) (hi := 145) (by omega) (by omega) pi94 pi72
          omega
  · by_cases h897 : m ≤ 897
    · by_cases h253 : m ≤ 253
      · have h := shortBlock (m := m) (lo := 146) (hi := 253) (by omega) (by omega) pi146 pi126
        omega
      · by_cases h465 : m ≤ 465
        · have h := shortBlock (m := m) (lo := 254) (hi := 465) (by omega) (by omega) pi254 pi232
          omega
        · have h := shortBlock (m := m) (lo := 466) (hi := 897) (by omega) (by omega) pi466 pi448
          omega
    · by_cases h1753 : m ≤ 1753
      · have h := shortBlock (m := m) (lo := 898) (hi := 1753) (by omega) (by omega) pi898 pi876
        omega
      · by_cases h3465 : m ≤ 3465
        · have h := shortBlock (m := m) (lo := 1754) (hi := 3465) (by omega) (by omega) pi1754 pi1732
          omega
        · have h := shortBlock (m := m) (lo := 3466) (hi := 4095) (by omega) (by omega) pi3466 pi2047
          omega


private theorem case2 : RamanujanCaseAt 2 := by
  refine ⟨11, ?_, ?_, ?_, ?_⟩
  · intro m hm
    change 2 ≤ shortPrimeCount m
    by_cases h : m ≤ 4095
    · exact finite_short2 m hm h
    · have hfour := atLeastFour m (by omega)
      omega
  · intro h
    exact (by decide +kernel : ¬ 2 ≤ shortPrimeCount 10) (h 10 (by decide))
  · change 2 * Nat.nth Nat.Prime 1 < 11
    rw [Nat.nth_prime_one_eq_three]
    decide
  · apply (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp
    decide +kernel


private theorem case3 : RamanujanCaseAt 3 := by
  refine ⟨17, ?_, ?_, ?_, ?_⟩
  · intro m hm
    change 3 ≤ shortPrimeCount m
    by_cases h : m ≤ 4095
    · exact finite_short3 m hm h
    · have hfour := atLeastFour m (by omega)
      omega
  · intro h
    exact (by decide +kernel : ¬ 3 ≤ shortPrimeCount 16) (h 16 (by decide))
  · change 2 * Nat.nth Nat.Prime 2 < 17
    rw [Nat.nth_prime_two_eq_five]
    decide
  · apply (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp
    decide +kernel


private theorem case4 : RamanujanCaseAt 4 := by
  refine ⟨29, ?_, ?_, ?_, ?_⟩
  · intro m hm
    change 4 ≤ shortPrimeCount m
    by_cases h : m ≤ 4095
    · exact finite_short4 m hm h
    · have hfour := atLeastFour m (by omega)
      omega
  · intro h
    exact (by decide +kernel : ¬ 4 ≤ shortPrimeCount 28) (h 28 (by decide))
  · change 2 * Nat.nth Nat.Prime 3 < 29
    rw [Nat.nth_prime_three_eq_seven]
    decide
  · apply (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp
    decide +kernel

theorem small_cases_prefix_ok : SmallCasesPrefixSpec := by
  refine ⟨?_, finite_double, finite_third⟩
  intro n hlo hhi
  rcases (show n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl | rfl | rfl
  · exact case2
  · exact case3
  · exact case4

#print axioms small_cases_prefix_ok
end RamanujanPrimesDag.SmallCasesPrefix

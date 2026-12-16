import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Simproc.Factors
import Mathlib.Tactic.GCongr

set_option maxHeartbeats 400000



open Classical

namespace SharpBounds

/-- Explicit all-N Turán–Kubilius variance bound for ω(n) with constant C. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    let μ : ℝ := ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
    (∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - μ) ^ 2) ≤ C * (N : ℝ) * μ

open Finset ArithmeticFunction Real

private noncomputable def recipPrime (n : ℕ) : ℝ := if n.Prime then (n:ℝ)⁻¹ else 0
private noncomputable def logRecipPrime (n : ℕ) : ℝ := if n.Prime then Real.log n / (n:ℝ) else 0
private noncomputable def cumRecip (N : ℕ) := ∑ n ∈ range (N+1), recipPrime n
private noncomputable def cumLogRecip (N : ℕ) := ∑ n ∈ range (N+1), logRecipPrime n

private theorem recip_nonneg (p : ℕ) : 0 ≤ recipPrime p := by
  unfold recipPrime
  split <;> positivity

private theorem logRecip_nonneg (p : ℕ) : 0 ≤ logRecipPrime p := by
  unfold logRecipPrime
  split
  · rename_i hp
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (Nat.cast_nonneg _)
  · exact le_rfl

private theorem log_recip_factor (n : ℕ) : logRecipPrime n = Real.log n * recipPrime n := by
  unfold recipPrime logRecipPrime
  split <;> simp only [div_eq_mul_inv, mul_zero]

private theorem logRecip_upper (N : ℕ) (hN : 1 ≤ N) :
    cumLogRecip N ≤ Real.log N + Real.log 4 := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  let S := (Icc 0 N).filter Nat.Prime
  have he : cumLogRecip N = ∑ p ∈ S, Real.log (p : ℝ) / p := by
    unfold cumLogRecip logRecipPrime S
    have hI : Icc 0 N = range (N+1) := by
      ext n
      simp only [mem_Icc, mem_range, Nat.zero_le, true_and, Nat.lt_succ_iff]
    rw [hI, Finset.sum_filter]
  have htheta : (∑ p ∈ S, Real.log (p : ℝ)) ≤ Real.log 4 * N := by
    simpa only [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, S] using
      (Chebyshev.theta_le_log4_mul_x (x := (N:ℝ)) (Nat.cast_nonneg _))
  have hterm (p : ℕ) (hp : p ∈ S) :
      (N : ℝ) * (Real.log p / (p : ℝ)) ≤ ((N / p : ℕ) + 1) * Real.log p := by
    have hprime := (Finset.mem_filter.mp hp).2
    have hp0 : (0:ℝ) < p := by exact_mod_cast hprime.pos
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    have hdiv : (N : ℝ) / p ≤ ((N / p : ℕ) : ℝ) + 1 := by
      apply (div_le_iff₀ hp0).mpr
      exact_mod_cast (by
        have hh := Nat.div_add_mod N p
        have hm := Nat.mod_lt N hprime.pos
        rw [Nat.add_mul, one_mul, Nat.mul_comm (N/p) p]
        omega : N ≤ (N/p+1)*p)
    calc
      _ = ((N:ℝ)/p) * Real.log p := by ring
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_right hdiv hlog
  have hfirst : (∑ p ∈ S, ((N / p : ℕ) : ℝ) * Real.log p) ≤ (N : ℝ) * Real.log N := by
    calc
      _ = ∑ p ∈ S, (vonMangoldt p) * ((N/p : ℕ) : ℝ) := by
        apply sum_congr rfl
        intro p hp
        rw [vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2, mul_comm]
      _ ≤ ∑ n ∈ Icc 0 N, (vonMangoldt n) * ((N/n : ℕ) : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        exact fun i _ _ => mul_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
      _ = ∑ n ∈ Icc 0 N, Real.log (n:ℝ) := by
        simp_rw [← ArithmeticFunction.log_apply, ← vonMangoldt_mul_zeta]
        rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le N), ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le N),
          sum_Ioc_mul_zeta_eq_sum]
        simp
      _ ≤ (N:ℝ) * Real.log N := by
        simp only [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le N), Nat.cast_zero, Real.log_zero, zero_add]
        calc
          _ ≤ ∑ _n ∈ Ioc 0 N, Real.log (N:ℝ) := by
            apply sum_le_sum
            intro n hn
            have hn0 : (0:ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
            exact Real.log_le_log hn0 (by exact_mod_cast (mem_Ioc.mp hn).2)
          _ = _ := by simp only [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  apply (mul_le_mul_iff_left₀ hNp).mp
  rw [he, mul_comm _ (N:ℝ), Finset.mul_sum]
  have hs := sum_le_sum hterm
  push_cast at hs
  simp only [add_mul, one_mul, Finset.sum_add_distrib] at hs
  nlinarith only [hs, hfirst, htheta]

private theorem recip_step (n : ℕ) (hn : 2 ≤ n) :
    cumRecip (n+1) - cumLogRecip (n+1) / Real.log (n+1 : ℕ) =
      cumRecip n - cumLogRecip n / Real.log n +
        cumLogRecip n * (1/Real.log n - 1/Real.log (n+1 : ℕ)) := by
  have hr : cumRecip (n+1) = cumRecip n + recipPrime (n+1) :=
    Finset.sum_range_succ recipPrime (n+1)
  have hb : cumLogRecip (n+1) = cumLogRecip n + logRecipPrime (n+1) :=
    Finset.sum_range_succ logRecipPrime (n+1)
  rw [hr,hb,log_recip_factor]
  have hn1 : (1:ℝ) < ((n+1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 < n+1)
  have hi : Real.log ↑(n+1 : ℕ) ≠ 0 := (Real.log_pos hn1).ne'
  have hj : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1<n))).ne'
  field_simp
  ring

private theorem recip_upper_after (N : ℕ) (hN : 64 ≤ N) :
    cumRecip N - cumLogRecip N / Real.log N ≤
      cumRecip 64 + Real.log (Real.log N) - Real.log (Real.log 64) +
        Real.log 4 * (1 / Real.log 64 - 1 / Real.log N) := by
  induction N,hN using Nat.le_induction with
  | base =>
    have hl : 0 ≤ Real.log (64:ℝ) := Real.log_nonneg (by norm_num)
    have hh : 0 ≤ cumLogRecip 64 := sum_nonneg fun n _ => logRecip_nonneg n
    norm_num only [Nat.cast_ofNat]
    linarith only [div_nonneg hh hl]
  | succ n hn ih =>
    rw [recip_step n (by omega)]
    have hn1 : (1:ℝ) < n := by exact_mod_cast (by omega : 1<n)
    have hn2 : (1:ℝ) < ((n+1:ℕ):ℝ) := by exact_mod_cast (by omega : 1<n+1)
    have ha := Real.log_pos hn1
    have hb := Real.log_pos hn2
    have hle : Real.log n ≤ Real.log (n+1:ℕ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
    have hdelta : 0 ≤ 1/Real.log n - 1/Real.log (n+1:ℕ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le ha hle)
    have hh := mul_le_mul_of_nonneg_right (logRecip_upper n (by omega)) hdelta
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at hlog
    have he : Real.log n * (1/Real.log n - 1/Real.log (n+1:ℕ)) =
        1 - Real.log n / Real.log (n+1:ℕ) := by field_simp
    nlinarith only [ih, hh, hlog, he]

private theorem recip_upper (N : ℕ) (hN : 3 ≤ N) :
    cumRecip N ≤ Real.log (Real.log N) + (5/3 : ℝ) := by
  have h64 : cumRecip 64 ≤ (343/200 : ℝ) := by
    norm_num [cumRecip, recipPrime, Finset.sum_range_succ]
  have hlog64 : Real.log (64:ℝ) = 6 * Real.log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]
    norm_num
  have hlog4 : Real.log (4:ℝ) = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have hloglog64 : Real.log (4:ℝ) ≤ Real.log (Real.log 64) :=
    Real.log_le_log (by norm_num) (by rw [hlog64]; linarith [Real.log_two_gt_d9])
  have hratio : Real.log 4 / Real.log 64 = (1/3:ℝ) := by
    rw [hlog4,hlog64]
    field_simp [Real.log_pos (by norm_num : (1:ℝ)<2) |>.ne']
    <;> ring
  by_cases hlarge : 64 ≤ N
  · have h1 : (1:ℝ)<N := by exact_mod_cast (by omega : 1<N)
    have hpos := Real.log_pos h1
    have hh := (div_le_div_of_nonneg_right (logRecip_upper N (by omega)) hpos.le)
    rw [add_div, div_self hpos.ne'] at hh
    have ha := recip_upper_after N hlarge
    have hh' : Real.log 4 * (1/Real.log 64 - 1/Real.log N) =
        1/3 - Real.log 4 / Real.log N := by
      rw [mul_sub, mul_one_div, mul_one_div, hratio]
    rw [hh'] at ha
    linarith only [ha, hh, h64, hloglog64, hlog4, Real.log_two_gt_d9]
  · have hmono : cumRecip N ≤ cumRecip 64 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      exact fun n _ _ => recip_nonneg n
    have h3 : (3:ℝ) ≤ N := by exact_mod_cast hN
    have hlog3 : (1:ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
    have hloglog3 : (1/20:ℝ) ≤ Real.log (Real.log 3) := by
      have hh := Real.le_log_one_add_of_nonneg (sub_nonneg.mpr hlog3)
      rw [add_sub_cancel] at hh
      refine le_trans ?_ hh
      apply (le_div_iff₀ (by linarith : (0:ℝ) < Real.log 3 - 1 + 2)).mpr
      linarith only [Real.log_three_gt_d9]
    have hh := Real.log_le_log (by linarith : 0 < Real.log 3)
      (Real.log_le_log (by norm_num) h3)
    linarith only [hmono, h64, hloglog3, hh]

private theorem sumOnes {α : Type*} (s : Finset α) : (∑ _ ∈ s, (1:ℕ)) = s.card := by simp

private theorem multiples_card (N p : ℕ) (hp : 0 < p) :
    ((Finset.Icc 1 N).filter (fun n => p ∣ n)).card = N/p := by
  have hset : (Finset.Icc 1 (N/p)).image (fun a => p*a) =
      (Finset.Icc 1 N).filter (fun n => p ∣ n) := by
    ext n
    constructor
    · rintro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha₁,ha₂⟩ := Finset.mem_Icc.mp ha
      have hpos : 0 < p*a := Nat.mul_pos hp ha₁
      have hle : p*a ≤ N := by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp ha₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos,hle⟩,⟨a,rfl⟩⟩
    · intro h
      obtain ⟨hn,⟨a,rfl⟩⟩ := Finset.mem_filter.mp h
      obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
      have ha₁ : 1 ≤ a := by
        by_contra! ha
        have he : a=0 := by omega
        simp [he] at hn₁
      have ha₂ : a ≤ N/p := (Nat.le_div_iff_mul_le hp).2 (by simpa only [Nat.mul_comm] using hn₂)
      exact Finset.mem_image.mpr ⟨a,Finset.mem_Icc.mpr ⟨ha₁,ha₂⟩,rfl⟩
  rw [← hset,Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hp h)]
  simp only [Nat.card_Icc,Nat.add_sub_cancel]

private theorem omega_first_moment (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, n.primeFactors.card) =
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, N / p := by
  let S := (Finset.Icc 1 N).filter Nat.Prime
  have factors (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      n.primeFactors = S.filter (fun p => p ∣ n) := by
    obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    ext p
    constructor
    · intro he
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp he
      have hpN := (Nat.le_of_dvd hn₁ hd).trans hn₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le,hpN⟩,hp⟩,hd⟩
    · intro he
      obtain ⟨hs,hd⟩ := Finset.mem_filter.mp he
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hs).2,hd,hn0⟩
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ S, if p ∣ n then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [factors n hn,← sumOnes,Finset.sum_filter]
    _ = ∑ p ∈ S, ∑ n ∈ Finset.Icc 1 N, if p ∣ n then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Finset.sum_filter,sumOnes]
      exact multiples_card N p ((Finset.mem_filter.mp hp).2.pos)


private theorem omega_average_bound (N : ℕ) (hN : 3 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ)) ≤
      (N : ℝ) * (Real.log (Real.log (N : ℝ)) + 5 / 3) := by
  let S := (Finset.Icc 1 N).filter Nat.Prime
  have hf : (∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ)) =
      ∑ p ∈ S, ((N/p : ℕ) : ℝ) := by
    exact_mod_cast omega_first_moment N
  have he : (∑ p ∈ S, (p:ℝ)⁻¹) = cumRecip N := by
    have hs : S = (Finset.range (N+1)).filter Nat.Prime := by
      ext p
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.one_le,h.1⟩,h.2⟩⟩
    rw [hs, Finset.sum_filter]
    rfl
  rw [hf]
  calc
    _ ≤ ∑ p ∈ S, (N:ℝ) * (p:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      have hp0 : (0:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ hp0).mpr (by exact_mod_cast Nat.div_mul_le_self N p)
    _ = (N:ℝ) * cumRecip N := by rw [← Finset.mul_sum,he]
    _ ≤ _ := mul_le_mul_of_nonneg_left (recip_upper N hN) (Nat.cast_nonneg _)

private def tkPrimes (N : ℕ) := (Icc 1 N).filter Nat.Prime
private noncomputable def tkMu (N : ℕ) : ℝ := ∑ p ∈ tkPrimes N, (p : ℝ)⁻¹
private noncomputable def tkDiag (N : ℕ) : ℝ := ∑ p ∈ tkPrimes N, ((p : ℝ)⁻¹)^2
private noncomputable def tkVar (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, ((n.primeFactors.card : ℝ)-tkMu N)^2

private theorem tkMu_eq (N : ℕ) : tkMu N = cumRecip N := by
  unfold tkMu tkPrimes cumRecip
  have h : (Icc 1 N).filter Nat.Prime = (range (N+1)).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_Icc, mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.one_le,h.1⟩,h.2⟩⟩
  rw [h, sum_filter]
  rfl

private theorem tkMu_nonneg (N : ℕ) : 0 ≤ tkMu N :=
  sum_nonneg fun _ _ => by positivity

private theorem tkMu_mono : Monotone tkMu := by
  intro a b hab
  unfold tkMu tkPrimes
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Icc_subset_Icc_right hab))
    (fun _ _ _ => by positivity)

private theorem tk_factors {N n : ℕ} (hn : n ∈ Icc 1 N) :
    n.primeFactors = (tkPrimes N).filter (fun p => p ∣ n) := by
  obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
  have hn0 : n ≠ 0 := by omega
  ext p
  simp only [tkPrimes, mem_filter, mem_Icc, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp,hd,_⟩
    exact ⟨⟨⟨hp.one_le, (Nat.le_of_dvd hn1 hd).trans hn2⟩, hp⟩,hd⟩
  · exact fun h => ⟨h.1.2,h.2,hn0⟩

private theorem tk_factor_sum {N n : ℕ} (hn : n ∈ Icc 1 N) :
    (n.primeFactors.card : ℝ) = ∑ p ∈ tkPrimes N, if p ∣ n then 1 else 0 := by
  rw [tk_factors hn, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private theorem tk_first_lower (N : ℕ) :
    (N : ℝ) * tkMu N - (tkPrimes N).card ≤
      ∑ n ∈ Icc 1 N, (n.primeFactors.card : ℝ) := by
  have h : (∑ n ∈ Icc 1 N, (n.primeFactors.card : ℝ)) =
      ∑ p ∈ tkPrimes N, ((N/p : ℕ) : ℝ) := by exact_mod_cast omega_first_moment N
  have hc : (∑ _ ∈ tkPrimes N, (1:ℝ)) = (tkPrimes N).card := by
    rw [sum_const, nsmul_eq_mul, mul_one]
  rw [h, tkMu, mul_sum, ← hc, ← sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  have hprime := (mem_filter.mp hp).2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hp' : N < (N/p+1)*p := by
    rw [Nat.add_mul, one_mul, Nat.mul_comm (N/p) p]
    have hdiv := Nat.div_add_mod N p
    have hmod := Nat.mod_lt N hprime.pos
    omega
  have hh : (N:ℝ)/p ≤ ((N/p : ℕ):ℝ)+1 := by
    apply (div_le_iff₀ hp0).mpr
    exact_mod_cast hp'.le
  rw [← div_eq_mul_inv]
  norm_num
  linarith only [hh]

private theorem tk_second_upper (N : ℕ) :
    (∑ n ∈ Icc 1 N, (n.primeFactors.card : ℝ)^2) ≤
      (N:ℝ) * ((tkMu N)^2 + tkMu N - tkDiag N) := by
  classical
  let S := tkPrimes N
  have hcount (p q : ℕ) (hp : p ∈ S) (hq : q ∈ S) :
      (∑ n ∈ Icc 1 N, if p ∣ n ∧ q ∣ n then (1:ℝ) else 0) ≤
        N * ((p : ℝ)⁻¹ * (q : ℝ)⁻¹ +
          (if p=q then (p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2 else 0)) := by
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp'.pos
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    by_cases he : p=q
    · subst q
      simp only [and_self, ite_true]
      rw [show (p:ℝ)⁻¹ * (p:ℝ)⁻¹ + ((p:ℝ)⁻¹ - ((p:ℝ)⁻¹)^2) =
        (p:ℝ)⁻¹ by ring]
      rw [multiples_card N p hp'.pos, ← div_eq_mul_inv]
      apply (le_div_iff₀ hp0).mpr
      exact_mod_cast Nat.div_mul_le_self N p
    · have hpp : ∀ n : ℕ, p ∣ n ∧ q ∣ n ↔ p*q ∣ n := by
        intro n
        exact ⟨fun h => Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp' hq').mpr he) h.1 h.2,
          fun h => ⟨dvd_trans (dvd_mul_right p q) h,dvd_trans (dvd_mul_left q p) h⟩⟩
      simp only [hpp, ite_eq_right he, add_zero]
      rw [multiples_card N (p*q) (Nat.mul_pos hp'.pos hq'.pos), ← mul_inv, ← div_eq_mul_inv]
      have hpq : (0 : ℝ) < (p:ℝ) * (q:ℝ) := by exact_mod_cast Nat.mul_pos hp'.pos hq'.pos
      apply (le_div_iff₀ hpq).mpr
      exact_mod_cast Nat.div_mul_le_self N (p*q)
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ p ∈ S, ∑ q ∈ S,
        if p ∣ n ∧ q ∣ n then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [tk_factor_sum hn, pow_two, sum_mul]
      apply sum_congr rfl
      intro p _
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      by_cases hp : p ∣ n <;> by_cases hq : q ∣ n <;> simp [hp,hq]
    _ = ∑ p ∈ S, ∑ q ∈ S, ∑ n ∈ Icc 1 N,
        if p ∣ n ∧ q ∣ n then (1:ℝ) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ p ∈ S, ∑ q ∈ S,
          N * ((p : ℝ)⁻¹ * (q : ℝ)⁻¹ +
            (if p=q then (p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2 else 0)) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq => hcount p q hp hq
    _ = _ := by
      have hsplit (p : ℕ) (hp : p ∈ S) :
          (∑ q ∈ S, if p=q then (p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2 else 0) =
            (p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2 := by
        rw [Finset.sum_ite_eq, ite_eq_left hp]
      have ha : (∑ p ∈ S, ∑ q ∈ S, (p : ℝ)⁻¹ * (q : ℝ)⁻¹) = (tkMu N)^2 := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two, tkMu, S]
      have hb : (∑ p ∈ S, ∑ q ∈ S, if p=q then (p:ℝ)⁻¹ - ((p:ℝ)⁻¹)^2 else 0) =
          tkMu N - tkDiag N := by
        rw [show (∑ p ∈ S, ∑ q ∈ S, if p=q then (p:ℝ)⁻¹ - ((p:ℝ)⁻¹)^2 else 0) =
          ∑ p ∈ S, ((p:ℝ)⁻¹ - ((p:ℝ)⁻¹)^2) from sum_congr rfl hsplit,
          Finset.sum_sub_distrib]
        rfl
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      simp only [← Finset.mul_sum] at ha
      rw [ha, hb]
      ring


private theorem tk_main_estimate (N : ℕ) :
    tkVar N ≤ (N:ℝ)*tkMu N + 2*tkMu N*(tkPrimes N).card - N*tkDiag N := by
  have hx : (∑ _ ∈ Icc 1 N, tkMu N ^ 2) = N * tkMu N ^ 2 := by
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
    norm_num
  have he : tkVar N =
      (∑ n ∈ Icc 1 N, (n.primeFactors.card : ℝ)^2) -
      2 * tkMu N * (∑ n ∈ Icc 1 N, (n.primeFactors.card : ℝ)) + N * tkMu N ^ 2 := by
    unfold tkVar
    rw [← hx, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [he]
  have hfirst := mul_le_mul_of_nonneg_left (tk_first_lower N)
    (show (0:ℝ) ≤ 2 * tkMu N by positivity [tkMu_nonneg N])
  nlinarith only [hfirst, tk_second_upper N]

private theorem tkResidues (N d : ℕ) (hd : 0 < d) :
    (tkPrimes N).card ≤ d.primeFactors.card + (N/d) * d.totient +
      ((range (N % d + 1)).filter (Nat.Coprime d)).card := by
  let C := (range (N+1)).filter (Nat.Coprime d)
  have sub : tkPrimes N ⊆ d.primeFactors ∪ C := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hi,hp⟩
    by_cases hc : d.Coprime p
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2),hc⟩)
    · have dvd : p ∣ d := by
        by_contra hnd
        exact hc ((hp.coprime_iff_not_dvd.mpr hnd).symm)
      exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp,dvd,hd.ne'⟩)
  let A := range (N/d) ×ˢ (range d).filter (Nat.Coprime d)
  let B := ({N/d} : Finset ℕ) ×ˢ (range (N%d+1)).filter (Nat.Coprime d)
  have hmap : C.card ≤ (A ∪ B).card := by
    apply card_le_card_of_injOn (fun p => (p/d,p%d))
    · intro p hp
      have pn := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
      have hc := (mem_filter.mp hp).2
      have hc' : d.Coprime (p%d) := by
        change Nat.gcd d (p%d) = 1
        rw [Nat.gcd_comm, ← Nat.gcd_rec]
        exact hc
      have hdiv := Nat.div_le_div_right (c := d) pn
      rcases lt_or_eq_of_le hdiv with ht | ht
      · exact mem_union_left _ (mem_product.mpr
          ⟨mem_range.mpr ht, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),hc'⟩⟩)
      · have hrem : p%d ≤ N%d := by
          have h1 := Nat.mod_add_div p d
          have h2 := Nat.mod_add_div N d
          rw [ht] at h1
          omega
        exact mem_union_right _ (mem_product.mpr
          ⟨mem_singleton.mpr ht,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hrem),hc'⟩⟩)
    · intro p _ q _ he
      have hf := congrArg Prod.fst he
      have hs := congrArg Prod.snd he
      change p/d = q/d at hf
      change p%d = q%d at hs
      calc
        p = p%d + d*(p/d) := (Nat.mod_add_div p d).symm
        _ = q%d + d*(q/d) := by rw [hf,hs]
        _ = q := Nat.mod_add_div q d
  have hcard := hmap.trans (card_union_le A B)
  simp only [A,B,card_product,card_range,card_singleton,one_mul,← Nat.totient_eq_card_coprime] at hcard
  exact ((card_le_card sub).trans (card_union_le _ _)).trans (by omega)

set_option maxHeartbeats 2400000 in
private theorem residue210 (r : Fin 210) :
    210 * ((range (r.val + 1)).filter (Nat.Coprime 210)).card ≤ 48 * r.val + 318 := by
  revert r
  decide +kernel

private theorem primeCount210Exact (N : ℕ) :
    210 * (tkPrimes N).card ≤ 48 * N + 1158 := by
  have h := tkResidues N 210 (by decide)
  have hp : (210:ℕ).primeFactors = {2,3,5,7} := by
    simp only [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
    decide
  have hf : (210:ℕ).primeFactors.card = 4 := by rw [hp]; decide
  have ht : (210:ℕ).totient = 48 := by
    rw [show (210:ℕ) = 30*7 by decide, Nat.totient_mul (by decide),
      show (30:ℕ).totient = 8 by decide, Nat.totient_prime (by decide : Nat.Prime 7)]
  rw [hf,ht] at h
  have hr := residue210 ⟨N%210, Nat.mod_lt _ (by decide)⟩
  change 210 * ((range (N%210+1)).filter (Nat.Coprime 210)).card ≤ 48*(N%210)+318 at hr
  have hd := Nat.mod_add_div N 210
  omega

private theorem primeCount2310 (N : ℕ) (hN : 30000 ≤ N) :
    40 * (tkPrimes N).card ≤ 9 * N := by
  have h := tkResidues N 2310 (by decide)
  have hp : (2310:ℕ).primeFactors = {2,3,5,7,11} := by
    simp only [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
    decide
  have hf : (2310:ℕ).primeFactors.card = 5 := by rw [hp]; decide
  have ht : (2310:ℕ).totient = 480 := by
    rw [show (2310:ℕ) = 210*11 by decide, Nat.totient_mul (by decide),
      show (210:ℕ).totient = 48 by decide, Nat.totient_prime (by decide : Nat.Prime 11)]
  rw [hf,ht] at h
  have hr := Finset.card_le_card (filter_subset_filter (Nat.Coprime 2310)
    (range_mono (Nat.succ_le_of_lt (Nat.mod_lt N (by decide : 0 < 2310)))))
  rw [← Nat.totient_eq_card_coprime, ht] at hr
  change ((range (N%2310+1)).filter (Nat.Coprime 2310)).card ≤ 480 at hr
  have hd := Nat.mod_add_div N 2310
  omega

private theorem tk_diag_lower (N : ℕ) (hN : 5 ≤ N) : (361/900 : ℝ) ≤ tkDiag N := by
  have hsub : ({2,3,5} : Finset ℕ) ⊆ tkPrimes N := by
    intro p hp
    rcases (by simpa only [mem_insert,mem_singleton] using hp : p = 2 ∨ p = 3 ∨ p = 5) with rfl|rfl|rfl
    all_goals exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by omega⟩,by decide⟩
  have hd := sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => sq_nonneg ((p:ℝ)⁻¹))
  norm_num [sum_insert, sum_singleton] at hd
  simpa only [tkDiag, inv_pow] using hd

private theorem tk_large (N : ℕ) (hN : 120 ≤ N) :
    tkVar N ≤ (29/20:ℝ) * N * tkMu N := by
  have hM : 0 ≤ tkMu N := tkMu_nonneg N
  have hN0 : (0:ℝ) ≤ N := by positivity
  have hD : 0 ≤ tkDiag N := sum_nonneg (fun _ _ => sq_nonneg _)
  have hd := tk_diag_lower N (by omega)
  by_cases hbig : 30000 ≤ N
  · have hc : (40:ℝ)*(tkPrimes N).card ≤ 9*N := by exact_mod_cast primeCount2310 N hbig
    nlinarith only [tk_main_estimate N, mul_nonneg hN0 hD,
      mul_le_mul_of_nonneg_left hc hM]
  have hp := primeCount210Exact N
  have hlog_pos := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
  by_cases hmid : 3860 ≤ N
  · have hc : (100:ℝ)*(tkPrimes N).card ≤ 23*N := by exact_mod_cast (show 100*(tkPrimes N).card ≤ 23*N by omega)
    have hl : Real.log (N:ℝ) ≤ Real.log (32768:ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (show N ≤ 32768 by omega))
    have hl' : Real.log (N:ℝ) ≤ 16 := by
      rw [show (32768:ℝ) = 2^15 by norm_num, Real.log_pow] at hl
      norm_num at hl
      nlinarith only [hl, Real.log_two_lt_d9]
    have hlog : Real.log (Real.log (N:ℝ)) ≤ 3 := by
      have h := Real.log_le_log hlog_pos hl'
      rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow] at h
      norm_num at h
      linarith only [h, Real.log_two_lt_d9]
    have hu : tkMu N ≤ 5 := by
      rw [tkMu_eq]
      linarith only [hlog, recip_upper N (by omega : 3 ≤ N)]
    have hd2 : tkMu N ≤ 20 * tkDiag N := by linarith only [hu,hd]
    nlinarith only [tk_main_estimate N, mul_le_mul_of_nonneg_left hc hM,
      mul_le_mul_of_nonneg_left hd2 hN0, mul_nonneg hN0 hM]
  · have hc : (40:ℝ)*(tkPrimes N).card ≤ 11*N := by exact_mod_cast (show 40*(tkPrimes N).card ≤ 11*N by omega)
    have hl : Real.log (N:ℝ) ≤ Real.log (4096:ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (show N ≤ 4096 by omega))
    have hl' : Real.log (N:ℝ) ≤ 9 := by
      rw [show (4096:ℝ) = 2^12 by norm_num, Real.log_pow] at hl
      norm_num at hl
      nlinarith only [hl, Real.log_two_lt_d9]
    have hlog : Real.log (Real.log (N:ℝ)) ≤ (7/3:ℝ) := by
      have h := Real.log_le_log hlog_pos hl'
      rw [show (9:ℝ) = 3^2 by norm_num, Real.log_pow] at h
      norm_num at h
      nlinarith only [h, Real.log_three_lt_d9]
    have hu : tkMu N ≤ 4 := by
      rw [tkMu_eq]
      linarith only [hlog, recip_upper N (by omega : 3 ≤ N)]
    have hd2 : tkMu N ≤ 10 * tkDiag N := by linarith only [hu,hd]
    nlinarith only [tk_main_estimate N, mul_le_mul_of_nonneg_left hc hM,
      mul_le_mul_of_nonneg_left hd2 hN0]
private theorem smallOmegaTwo (n : ℕ) (hn : 3 ≤ n) (hn' : n < 30) :
    1 ≤ n.primeFactors.card ∧ n.primeFactors.card ≤ 2 := by
  interval_cases n <;> simp only [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat] <;> decide

private theorem smallOmegaThree (n : ℕ) (hn : 3 ≤ n) (hn' : n < 120) :
    1 ≤ n.primeFactors.card ∧ n.primeFactors.card ≤ 3 := by
  interval_cases n <;> simp only [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat] <;> decide

private theorem smallMuFive : 1 ≤ tkMu 5 := by
  rw [tkMu_eq]
  norm_num [cumRecip, recipPrime, sum_range_succ]

private theorem smallMuThirty : (153/100 : ℝ) ≤ tkMu 30 := by
  rw [tkMu_eq]
  norm_num [cumRecip, recipPrime, sum_range_succ]

private theorem smallMu119 : tkMu 119 ≤ 2 := by
  rw [tkMu_eq]
  norm_num [cumRecip, recipPrime, sum_range_succ]

private theorem tk_small (N : ℕ) (hN : 5 ≤ N) (hN' : N < 120) :
    tkVar N ≤ (29/20:ℝ) * N * tkMu N := by
  let m := tkMu N
  have hlo : 1 ≤ m := smallMuFive.trans (tkMu_mono hN)
  have hhi : m ≤ 2 := (tkMu_mono (by omega : N ≤ 119)).trans smallMu119
  have hsum : ∀ n ∈ Icc 3 N, ((n.primeFactors.card : ℝ) - m)^2 ≤ (29/20:ℝ) * m := by
    intro n hn
    obtain ⟨hnl,hnu⟩ := mem_Icc.mp hn
    have homega := smallOmegaThree n hnl (by omega)
    generalize hk : n.primeFactors.card = k at homega ⊢
    have key : 0 ≤ (m-1)*(2-m) := mul_nonneg (by linarith) (by linarith)
    rcases homega with ⟨hl,hu⟩
    interval_cases k
    · norm_num
      nlinarith only [hlo,hhi,key]
    · norm_num
      nlinarith only [hlo,hhi,key]
    · have hn30 : 30 ≤ N := by
        by_contra h
        have hlow := smallOmegaTwo n hnl (by omega)
        omega
      have hm30 : (153/100 : ℝ) ≤ m := smallMuThirty.trans (tkMu_mono hn30)
      norm_num
      nlinarith only [hhi,hm30,mul_nonneg (show 0 ≤ m-153/100 by linarith)
        (show 0 ≤ 447/100-m by linarith)]
  have hpart : (Icc 1 N) = insert 1 (insert 2 (Icc 3 N)) := by
    ext n
    simp only [mem_Icc, mem_insert]
    omega
  have h0 : (1:ℕ).primeFactors.card = 0 := by simp
  have h1 : (2:ℕ).primeFactors.card = 1 := by simp [Nat.prime_two.primeFactors]
  have hhead : m^2 + (1-m)^2 ≤ (29/10:ℝ)*m := by
    have hprod := mul_nonneg (show 0 ≤ m-1 by linarith) (show 0 ≤ 2-m by linarith)
    nlinarith only [hlo,hhi,hprod]
  have htail := sum_le_sum hsum
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc] at htail
  have hcard : (N+1-3 : ℕ) = N-2 := by omega
  rw [hcard, Nat.cast_sub (by omega : 2 ≤ N)] at htail
  unfold tkVar
  change (∑ n ∈ Icc 1 N, ((n.primeFactors.card : ℝ) - m)^2) ≤ _
  rw [hpart, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
    sum_insert (by simp only [mem_Icc]; omega), h0, h1]
  norm_num at htail ⊢
  nlinarith only [hhead,htail]

private theorem tk_tiny (N : ℕ) (hN : 2 ≤ N) (hN' : N < 5) :
    tkVar N ≤ (29/20:ℝ) * N * tkMu N := by
  interval_cases N
  · rw [tkVar, tkMu_eq, show Icc 1 2 = ({1,2} : Finset ℕ) by decide]
    norm_num [cumRecip, recipPrime, sum_range_succ, ← Nat.toFinset_factors,
      Nat.primeFactorsList_ofNat, sum_insert]
  · rw [tkVar, tkMu_eq, show Icc 1 3 = ({1,2,3} : Finset ℕ) by decide]
    norm_num [cumRecip, recipPrime, sum_range_succ, ← Nat.toFinset_factors,
      Nat.primeFactorsList_ofNat, sum_insert]
  · rw [tkVar, tkMu_eq, show Icc 1 4 = ({1,2,3,4} : Finset ℕ) by decide]
    norm_num [cumRecip, recipPrime, sum_range_succ, ← Nat.toFinset_factors,
      Nat.primeFactorsList_ofNat, sum_insert]

theorem target_bound : target_pred (29/20) := by
  refine ⟨by norm_num, fun N hN => ?_⟩
  have hm : (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1:ℝ)/(p:ℝ)) = tkMu N := by
    simp only [tkMu, tkPrimes, one_div]
  simp only [hm]
  change tkVar N ≤ (29/20:ℝ) * N * tkMu N
  by_cases hlarge : 120 ≤ N
  · exact tk_large N hlarge
  · by_cases hsmall : 5 ≤ N
    · exact tk_small N hsmall (by omega)
    · exact tk_tiny N hN (by omega)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

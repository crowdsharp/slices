import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B22TotientSummatoryWalfiszErrorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B22TotientSummatoryWalfiszErrorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under to/b22-totient-summatory-walfisz-error/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: for all `x ≥ 2`,
    `|∑_{n ≤ x} φ(n) - (3 / π²) * x²| ≤ C * x * log x`. -/
def B22TotientSummatoryWalfiszErrorBound (C : ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x →
    |(∑ n ∈ Finset.Icc 1 (Nat.floor x), (Nat.totient n : ℝ)) - (3 / Real.pi ^ 2) * x ^ 2| ≤
      C * x * Real.log x

open Finset Filter ArithmeticFunction
open scoped Topology


private noncomputable def linSum (m : ℕ) : ℝ := ∑ k ∈ Icc 1 m, (k:ℝ)

private theorem lin_sum (m : ℕ) : linSum m = (m:ℝ)*((m:ℝ)+1)/2 := by
  induction m with
  | zero => norm_num [linSum]
  | succ m ih =>
    unfold linSum at ih ⊢
    rw [show Icc 1 (m+1) = insert (m+1) (Icc 1 m) by
      ext j
      simp only [mem_Icc,mem_insert]
      omega,
      sum_insert (by simp only [mem_Icc]; omega), ih, Nat.cast_succ]
    ring

private theorem lin_approx (y : ℝ) (hy : 1 ≤ y) :
    |linSum ⌊y⌋₊ - y^2/2| ≤ y/2 := by
  let m := (⌊y⌋₊:ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hm : m ≤ y := Nat.floor_le (by linarith only [hy])
  have hm' : y ≤ m+1 := (Nat.lt_floor_add_one y).le
  rw [lin_sum,abs_le]
  change -(y/2) ≤ m*(m+1)/2-y^2/2 ∧ m*(m+1)/2-y^2/2 ≤ y/2
  exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr hm') (show 0 ≤ y+m by linarith only [hm0,hy])],
    by nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ y+m+1 by linarith only [hm0,hy])]⟩

private theorem totient_moebius (n : ℕ) (hn : 0 < n) :
    (Nat.totient n:ℝ) = ∑ d ∈ n.divisors, (moebius d:ℝ)*((n/d:ℕ):ℝ) := by
  have hz (n : ℕ) (_ : 0 < n) :
      (∑ d ∈ n.divisors, (Nat.totient d:ℝ)) = (n:ℝ) := by
    exact_mod_cast Nat.sum_totient n
  have hm := (sum_eq_iff_sum_mul_moebius_eq.mp hz) n hn
  rw [Nat.sum_divisorsAntidiagonal (fun d k => (moebius d:ℝ)*(k:ℝ))] at hm
  exact hm.symm

private theorem totient_sum (N : ℕ) :
    (∑ n ∈ Icc 1 N, (Nat.totient n:ℝ)) =
      ∑ d ∈ Icc 1 N, (moebius d:ℝ) * linSum (N/d) := by
  have hd (n : ℕ) (hn : n ∈ Icc 1 N) :
      n.divisors = (Icc 1 N).filter (fun d => d ∣ n) := by
    have hn' := mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    ext d
    simp only [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn'.1,
      (Nat.le_of_dvd hn'.1 h.1).trans hn'.2⟩,h.1⟩, fun h => ⟨h.2,hn0⟩⟩
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N,
      if d ∣ n then (moebius d:ℝ)*((n/d:ℕ):ℝ) else 0 := by
        apply sum_congr rfl
        intro n hn
        rw [totient_moebius n (mem_Icc.mp hn).1, hd n hn, ← sum_filter]
    _ = ∑ d ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
      if d ∣ n then (moebius d:ℝ)*((n/d:ℕ):ℝ) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      rw [← sum_filter, ← mul_sum, linSum]
      congr 1
      symm
      refine sum_bij (fun k _ => d*k) ?_ ?_ ?_ ?_
      · intro k hk
        have h := mem_Icc.mp hk
        have hn := (Nat.le_div_iff_mul_le hd0).mp h.2
        exact mem_filter.mpr ⟨mem_Icc.mpr
          ⟨Nat.mul_pos hd0 h.1, by simpa only [Nat.mul_comm] using hn⟩,dvd_mul_right d k⟩
      · intro a _ b _ he
        exact Nat.eq_of_mul_eq_mul_left hd0 he
      · intro n hn
        rcases mem_filter.mp hn with ⟨h,⟨k,rfl⟩⟩
        have hh := mem_Icc.mp h
        refine ⟨k, mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hd0).mpr ?_⟩,rfl⟩
        · by_contra! h0
          have hk : k = 0 := by omega
          simp [hk] at hh
        · simpa only [Nat.mul_comm] using hh.2
      · intro k _
        rw [Nat.mul_comm d k, Nat.mul_div_cancel _ hd0]

private noncomputable def recipPow (p k : ℕ) : ℝ := ((k:ℝ)^p)⁻¹

private theorem recipSummable (p : ℕ) (hp : 1 < p) :
    Summable (recipPow p) := Real.summable_nat_pow_inv.mpr hp

private theorem cast_series (f : ℕ → ℂ) (g : ℕ → ℝ) (h : ∀ n, f n = (g n:ℂ)) :
    LSeries f 2 = ((∑' n : ℕ, g n * recipPow 2 n : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [LSeries.term_of_ne_zero' (by norm_num : (2:ℂ) ≠ 0), h]
  simp [recipPow, div_eq_mul_inv]

private noncomputable def zeta2 : ℝ := ∑' k : ℕ, recipPow 2 (k+1)

private noncomputable def weight (n : ℕ) : ℝ := (moebius n:ℝ) * recipPow 2 n

private theorem weight_abs (n : ℕ) : |weight n| ≤ recipPow 2 n := by
  have h0 : 0 ≤ recipPow 2 n := by unfold recipPow; positivity
  have hm : |(moebius n:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := n))
  rw [weight,abs_mul, abs_of_nonneg h0]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hm h0

private theorem weight_summable : Summable weight := by
  apply (recipSummable 2 (by decide)).of_norm_bounded
  simpa only [Real.norm_eq_abs] using weight_abs

private theorem zeta_weight : zeta2 * (∑' n, weight n) = 1 := by
  have hw := LSeries_one_mul_Lseries_moebius (s := 2) (by norm_num)
  rw [cast_series (1 : ℕ → ℂ) (fun _ => 1) (fun _ => by simp),
    cast_series (fun n => (moebius n:ℂ)) (fun n => (moebius n:ℝ)) (fun _ => by norm_cast)] at hw
  have hz : (∑' n, recipPow 2 n) = zeta2 := by
    have ht := (recipSummable 2 (by decide)).sum_add_tsum_nat_add 1
    simpa [zeta2, recipPow] using ht.symm
  simp only [one_mul,hz] at hw
  exact_mod_cast hw


private theorem tail_comparison (p m : ℕ) (hp : 1 < p) (hm : 0 < m) (B : ℕ → ℝ)
    (hB : ∀ k, 0 ≤ B k)
    (hstep : ∀ k, 0 < k → recipPow p (k+1) ≤ B k - B (k+1)) :
    (∑' k : ℕ, recipPow p (k+m+1)) ≤ B m := by
  have hs : Summable (fun k : ℕ => recipPow p (k+m+1)) := by
    simpa only [Nat.add_assoc] using (summable_nat_add_iff (m+1)).2 (recipSummable p hp)
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat
  refine Eventually.of_forall fun K => ?_
  have hf (j : ℕ) : (∑ k ∈ range j, recipPow p (k+m+1)) ≤ B m - B (j+m) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ]
      have hh := hstep (j+m) (by omega)
      have hj : j+m+1 = j.succ+m := by omega
      rw [hj] at hh
      linarith only [ih,hh,show recipPow p (j.succ+m) = recipPow p (j+m+1) by rw [hj]]
  linarith only [hf K,hB (K+m)]

private theorem tail_sq (m : ℕ) (hm : 0 < m) :
    (∑' k : ℕ, recipPow 2 (k+m+1)) ≤ 1/(m:ℝ) := by
  apply tail_comparison 2 m (by decide) hm (fun k => 1/(k:ℝ))
    (fun _ => by positivity)
  intro k hk
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (0:ℝ) < (k:ℝ)+1 := by positivity
  simp only [recipPow,Nat.cast_add,Nat.cast_one]
  field_simp
  nlinarith only [hk0]

private theorem totient_main_series : (∑' n, weight n) = 6 / Real.pi^2 := by
  have h := zeta_weight
  have hζ : zeta2 = Real.pi^2/6 := by
    have hz : (∑' n, recipPow 2 n) = zeta2 := by
      have h₀ := (recipSummable 2 (by decide)).sum_add_tsum_nat_add 1
      simpa [zeta2,recipPow] using h₀.symm
    rw [← hz]
    simpa only [recipPow,one_div] using hasSum_zeta_two.tsum_eq
  rw [hζ] at h
  apply (eq_div_iff (pow_ne_zero 2 Real.pi_pos.ne')).2
  linarith only [show (Real.pi^2/6)*(∑' n,weight n)=1 from h]

private theorem totient_error (x : ℝ) (hx : 2 ≤ x) :
    |(∑ n ∈ Icc 1 ⌊x⌋₊, (Nat.totient n:ℝ)) - 3/Real.pi^2*x^2| ≤
      x/2*(1+Real.log x)+x^2/(2*(⌊x⌋₊:ℝ)) := by
  let N := ⌊x⌋₊
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hN : 2 ≤ N := (Nat.le_floor_iff hx0).2 (by exact_mod_cast hx)
  have hn' : (N:ℝ) ≤ x := Nat.floor_le hx0
  let A : ℝ := x^2/2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hz : 3/Real.pi^2*x^2 = A * (∑' n, weight n) := by
    rw [totient_main_series]
    dsimp [A]
    ring
  have hrange : range (N+1) = insert 0 (Icc 1 N) := by
    ext k
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  have hsplit : (∑' n, weight n) = (∑ d ∈ Icc 1 N, weight d) + ∑' i, weight (i+(N+1)) := by
    rw [← weight_summable.sum_add_tsum_nat_add (N+1), hrange,
      sum_insert (by simp only [mem_Icc]; omega : 0 ∉ Icc 1 N)]
    simp [weight,recipPow]
  have ht : |∑' i, weight (i+(N+1))| ≤ 1/(N:ℝ) := by
    have hs := (summable_nat_add_iff (N+1)).2 weight_summable
    calc
      _ ≤ ∑' i, |weight (i+(N+1))| := by
        simpa only [Real.norm_eq_abs] using
          (norm_tsum_le_tsum_norm (f := fun i : ℕ => weight (i+(N+1))) hs.norm)
      _ ≤ ∑' i, recipPow 2 (i+(N+1)) :=
        hs.abs.tsum_le_tsum (fun i => weight_abs (i+(N+1)))
          ((summable_nat_add_iff (N+1)).2 (recipSummable 2 (by decide)))
      _ ≤ _ := by simpa only [Nat.add_assoc] using tail_sq N (by omega)
  have hs : (∑ d ∈ Icc 1 N, (d:ℝ)⁻¹) ≤ 1+Real.log x := by
    have hh := harmonic_floor_le_one_add_log x (by linarith only [hx])
    simpa only [N,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using hh
  change |(∑ n ∈ Icc 1 N, (Nat.totient n:ℝ)) - 3/Real.pi^2*x^2| ≤
    x/2*(1+Real.log x)+x^2/(2*(N:ℝ))
  rw [totient_sum, hz, hsplit, mul_add, sub_add_eq_sub_sub, mul_sum, ← sum_sub_distrib]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hA]
  have he :
      (∑ d ∈ Icc 1 N, |(moebius d:ℝ)*linSum (N/d) - A*weight d|) ≤
        x/2*(1+Real.log x) := by
    calc
      _ ≤ ∑ d ∈ Icc 1 N, (x/2*(d:ℝ)⁻¹) := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hd1,hdN⟩ := mem_Icc.mp hd
        have hd0 : (0:ℝ) < d := by exact_mod_cast hd1
        have hr : 1 ≤ x/(d:ℝ) := (le_div_iff₀ hd0).2
          (by rw [one_mul]; exact (by exact_mod_cast hdN : (d:ℝ) ≤ N).trans hn')
        have hμ : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
        rw [show (moebius d:ℝ)*linSum (N/d) - A*weight d =
          (moebius d:ℝ)*(linSum ⌊x/(d:ℝ)⌋₊ - (x/(d:ℝ))^2/2) by
            rw [Nat.floor_div_natCast]; simp only [A,weight,recipPow,div_pow]; ring,
          abs_mul]
        refine (mul_le_mul_of_nonneg_right hμ (abs_nonneg _)).trans ?_
        rw [one_mul, show x/2*(d:ℝ)⁻¹ = (x/(d:ℝ))/2 by ring]
        exact lin_approx _ hr
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hs (by positivity)
  have he' := (abs_sum_le_sum_abs (s := Icc 1 N)
    (f := fun d => (moebius d:ℝ)*linSum (N/d) - A*weight d)).trans he
  have htail := mul_le_mul_of_nonneg_left ht hA
  have heq : A*(1/(N:ℝ)) = x^2/(2*(N:ℝ)) := by dsimp [A]; ring
  rw [heq] at htail
  exact add_le_add he' htail

private theorem mainCoeffLower : (0.303:ℝ) ≤ 3/Real.pi^2 := by
  apply (le_div_iff₀ (pow_pos Real.pi_pos _)).2
  have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d6.le 2
  nlinarith only [h]

private theorem mainCoeffUpper : 3/Real.pi^2 ≤ (0.305:ℝ) := by
  apply (div_le_iff₀ (pow_pos Real.pi_pos _)).2
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.141592) Real.pi_gt_d6.le 2
  nlinarith only [h]

private theorem totient_small_window (x l u T : ℝ) (hl : 2 ≤ l) (hx : l ≤ x)
    (hu : x ≤ u) (h1 : T - 0.303*l^2 ≤ 0.69*l) (h2 : 0.305*u^2 - T ≤ 0.69*l) :
    |T - 3/Real.pi^2*x^2| ≤ x*Real.log x := by
  have hx0 : 0 ≤ x := by linarith only [hl,hx]
  have hl0 : 0 ≤ l := by linarith only [hl]
  have h2x : (2:ℝ) ≤ x := hl.trans hx
  have hlog := (Real.log_le_log (by norm_num : (0:ℝ)<2) h2x)
  have hlog' : (0.69:ℝ) ≤ Real.log x := by linarith only [hlog,Real.log_two_gt_d9]
  have hsum : (0.69:ℝ)*l ≤ x*Real.log x := calc
    _ ≤ (0.69:ℝ)*x := mul_le_mul_of_nonneg_left hx (by norm_num)
    _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hlog' hx0
  have hw1 := mul_le_mul mainCoeffLower (pow_le_pow_left₀ hl0 hx 2)
    (sq_nonneg l) (by positivity : 0 ≤ 3/Real.pi^2)
  have hw2 := mul_le_mul mainCoeffUpper (pow_le_pow_left₀ hx0 hu 2)
    (sq_nonneg x) (by norm_num : (0:ℝ) ≤ 0.305)
  exact abs_le.mpr ⟨by linarith only [hsum,h2,hw2],by linarith only [hsum,h1,hw1]⟩

private theorem totient_large_window (x : ℝ) (hx : 10 ≤ x) :
    |(∑ n ∈ Icc 1 ⌊x⌋₊, (Nat.totient n:ℝ)) - 3/Real.pi^2*x^2| ≤ x*Real.log x := by
  let N := ⌊x⌋₊
  have hx0 : 0 ≤ x := by linarith only [hx]
  have N10 : 10 ≤ N := (Nat.le_floor_iff hx0).2 (by exact_mod_cast hx)
  have hN10 : (10:ℝ) ≤ N := by exact_mod_cast N10
  have hnpos : 0 < (N:ℝ) := by linarith only [hN10]
  have hstep : x ≤ (N:ℝ)+1 := (Nat.lt_floor_add_one x).le
  have hdiv : x/(N:ℝ) ≤ 11/10 := by
    apply (div_le_iff₀ hnpos).2
    linarith only [hstep,hN10]
  have hlog : (2.1:ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<10) hx
    rw [show (10:ℝ)=2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at h
    linarith only [h,Real.log_two_gt_d9,Real.log_five_gt_d9]
  have he := totient_error x (by linarith only [hx])
  refine he.trans ?_
  rw [show x^2/(2*(N:ℝ)) = x/2*(x/(N:ℝ)) by ring]
  nlinarith only [mul_nonneg hx0 (sub_nonneg.mpr hdiv), mul_nonneg hx0 (sub_nonneg.mpr hlog)]

theorem target_bound : B22TotientSummatoryWalfiszErrorBound (1) := by
  intro x hx
  by_cases hb : 10 ≤ x
  · simpa only [one_mul] using totient_large_window x hb
  let n := ⌊x⌋₊
  have hn2 : 2 ≤ n := (Nat.le_floor_iff (by linarith only [hx])).2 (by exact_mod_cast hx)
  have hnx : (n:ℝ) ≤ x := Nat.floor_le (by linarith only [hx])
  have hx1 : x ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one x).le
  have hn9 : n ≤ 9 := by
    by_contra! hc
    exact hb ((by exact_mod_cast hc : (10:ℝ) ≤ n).trans hnx)
  rw [one_mul]
  change |(∑ i ∈ Icc 1 n, (Nat.totient i:ℝ)) - 3/Real.pi^2*x^2| ≤ x*Real.log x
  apply totient_small_window x (n:ℝ) ((n:ℝ)+1) _ (by exact_mod_cast hn2) hnx hx1
  · interval_cases n
    · have hs : (∑ i ∈ Icc 1 2, (Nat.totient i:ℝ)) = 2 := by
        exact_mod_cast (show (∑ i ∈ Icc 1 2, Nat.totient i) = 2 by decide)
      rw [hs]
      norm_num
    · have hs : (∑ i ∈ Icc 1 3, (Nat.totient i:ℝ)) = 4 := by
        exact_mod_cast (show (∑ i ∈ Icc 1 3, Nat.totient i) = 4 by decide)
      rw [hs]
      norm_num
    · have hs : (∑ i ∈ Icc 1 4, (Nat.totient i:ℝ)) = 6 := by
        exact_mod_cast (show (∑ i ∈ Icc 1 4, Nat.totient i) = 6 by decide)
      rw [hs]
      norm_num
    · have hs : (∑ i ∈ Icc 1 5, (Nat.totient i:ℝ)) = 10 := by
        exact_mod_cast (show (∑ i ∈ Icc 1 5, Nat.totient i) = 10 by decide)
      rw [hs]
      norm_num
    · have hs : (∑ i ∈ Icc 1 6, (Nat.totient i:ℝ)) = 12 := by
        exact_mod_cast (show (∑ i ∈ Icc 1 6, Nat.totient i) = 12 by decide)
      rw [hs]
      norm_num
    · have hs : (∑ i ∈ Icc 1 7, (Nat.totient i:ℝ)) = 18 := by
        exact_mod_cast (show (∑ i ∈ Icc 1 7, Nat.totient i) = 18 by decide)
      rw [hs]
      norm_num
    · have hs : (∑ i ∈ Icc 1 8, (Nat.totient i:ℝ)) = 22 := by
        exact_mod_cast (show (∑ i ∈ Icc 1 8, Nat.totient i) = 22 by decide)
      rw [hs]
      norm_num
    · have hs : (∑ i ∈ Icc 1 9, (Nat.totient i:ℝ)) = 28 := by
        exact_mod_cast (show (∑ i ∈ Icc 1 9, Nat.totient i) = 28 by decide)
      rw [hs]
      norm_num
  · interval_cases n
    · have hs : (∑ i ∈ Icc 1 2, (Nat.totient i:ℝ)) = 2 := by
        exact_mod_cast (show (∑ i ∈ Icc 1 2, Nat.totient i) = 2 by decide)
      rw [hs]
      norm_num
    · have hs : (∑ i ∈ Icc 1 3, (Nat.totient i:ℝ)) = 4 := by
        exact_mod_cast (show (∑ i ∈ Icc 1 3, Nat.totient i) = 4 by decide)
      rw [hs]
      norm_num
    · have hs : (∑ i ∈ Icc 1 4, (Nat.totient i:ℝ)) = 6 := by
        exact_mod_cast (show (∑ i ∈ Icc 1 4, Nat.totient i) = 6 by decide)
      rw [hs]
      norm_num
    · have hs : (∑ i ∈ Icc 1 5, (Nat.totient i:ℝ)) = 10 := by
        exact_mod_cast (show (∑ i ∈ Icc 1 5, Nat.totient i) = 10 by decide)
      rw [hs]
      norm_num
    · have hs : (∑ i ∈ Icc 1 6, (Nat.totient i:ℝ)) = 12 := by
        exact_mod_cast (show (∑ i ∈ Icc 1 6, Nat.totient i) = 12 by decide)
      rw [hs]
      norm_num
    · have hs : (∑ i ∈ Icc 1 7, (Nat.totient i:ℝ)) = 18 := by
        exact_mod_cast (show (∑ i ∈ Icc 1 7, Nat.totient i) = 18 by decide)
      rw [hs]
      norm_num
    · have hs : (∑ i ∈ Icc 1 8, (Nat.totient i:ℝ)) = 22 := by
        exact_mod_cast (show (∑ i ∈ Icc 1 8, Nat.totient i) = 22 by decide)
      rw [hs]
      norm_num
    · have hs : (∑ i ∈ Icc 1 9, (Nat.totient i:ℝ)) = 28 := by
        exact_mod_cast (show (∑ i ∈ Icc 1 9, Nat.totient i) = 28 by decide)
      rw [hs]
      norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

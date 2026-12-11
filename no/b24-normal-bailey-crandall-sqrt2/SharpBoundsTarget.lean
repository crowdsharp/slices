/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24NormalBaileyCrandallSqrt2Bound (α : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24NormalBaileyCrandallSqrt2Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/no/b24-normal-bailey-crandall-sqrt2/ (exclude .lake/) -/

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Bailey–Crandall (2002) — the number of 1-bits among the first
    `N` binary digits of `√2` grows at least as `c * N^α` (Bailey–Crandall: `α = 1/2`). -/
def B24NormalBaileyCrandallSqrt2Bound (α : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let ones := ((Finset.Icc 1 N).filter (fun k => Nat.floor (Real.sqrt 2 * (2 : ℝ) ^ k) % 2 = 1)).card
    c * (N : ℝ) ^ α ≤ (ones : ℝ)

private def weight (n : ℕ) : ℕ := (Nat.digits 2 n).sum

private theorem weight_div (n : ℕ) : weight n = n % 2 + weight (n / 2) := by
  rcases eq_or_ne n 0 with rfl|hn
  · decide
  · unfold weight
    rw [Nat.digits_eq_cons_digits_div (by decide : 1<2) hn, List.sum_cons]

private theorem weight_succ_le (n : ℕ) : weight (n+1) ≤ weight n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [weight_div (n+1),weight_div n]
    by_cases h : n % 2 = 0
    · rw [show (n+1)/2 = n/2 by omega,show (n+1)%2 = 1 by omega,h]
      omega
    · rw [show (n+1)/2 = n/2+1 by omega,show (n+1)%2=0 by omega,
        show n%2=1 by omega]
      have h' := ih (n/2) (by omega)
      omega

private theorem weight_add_le (m n : ℕ) : weight (m+n) ≤ weight m + weight n := by
  induction h : m+n using Nat.strong_induction_on generalizing m n with
  | ind k ih =>
    by_cases hzero : k = 0
    · have hm : m = 0 := by omega
      subst m
      rw [← h]
      simp [weight]
    have hd : m/2+n/2 < k := by omega
    have hq := ih (m/2+n/2) hd (m/2) (n/2) rfl
    rw [← h, weight_div (m+n), weight_div m, weight_div n]
    by_cases hf : m%2+n%2 < 2
    · rw [show (m+n)/2 = m/2+n/2 by omega, show (m+n)%2 = m%2+n%2 by omega]
      omega
    · rw [show (m+n)/2 = m/2+n/2+1 by omega, show (m+n)%2=0 by omega]
      have hs := weight_succ_le (m/2+n/2)
      omega

private theorem weight_twice (n : ℕ) : weight (2*n) = weight n := by
  rw [weight_div (2*n),show (2*n)%2=0 by omega,show (2*n)/2=n by omega,zero_add]

private theorem weight_mul_le (m n : ℕ) : weight (m*n) ≤ weight m * weight n := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m=0
    · subst m
      simp [weight]
    have hh := ih (m/2) (by omega)
    rw [weight_div m, add_mul]
    have hdecomp : m*n = (m%2)*n + 2*(m/2*n) := by
      rw [← mul_assoc, ← add_mul]
      congr 1
      omega
    rw [hdecomp]
    refine (weight_add_le _ _).trans ?_
    rw [weight_twice]
    rcases (show m%2=0 ∨ m%2=1 by omega) with h|h <;> simp [h,weight] at hh ⊢ <;> omega

private theorem weight_div_pow (n k : ℕ) : weight (n/2^k) ≤ weight n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    exact (show weight (n/2^k/2) ≤ weight (n/2^k) by rw [weight_div (n/2^k)]; omega).trans ih

private theorem weight_run (k : ℕ) : weight (2^k-1) = k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hp : 0 < 2^k := by positivity
    rw [pow_succ,weight_div (2^k*2-1),show (2^k*2-1)%2=1 by omega,
      show (2^k*2-1)/2=2^k-1 by omega,ih]
    omega

private noncomputable def binaryPrefix (N : ℕ) : ℕ :=
  Nat.floor (Real.sqrt 2 * (2:ℝ)^N)

private theorem prefix_div (N : ℕ) : binaryPrefix (N+1)/2 = binaryPrefix N := by
  unfold binaryPrefix
  rw [← Nat.floor_div_natCast]
  congr 1
  simp only [pow_succ,Nat.cast_ofNat]
  ring

private theorem prefix_weight (N : ℕ) :
    weight (binaryPrefix N) = ((Finset.Icc 1 N).filter fun k => binaryPrefix k % 2 = 1).card + 1 := by
  induction N with
  | zero =>
    have h : binaryPrefix 0=1 := by
      unfold binaryPrefix
      simp only [pow_zero,mul_one]
      apply (Nat.floor_eq_iff (by positivity)).2
      norm_num only [Nat.cast_one,Nat.cast_ofNat]
      have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
      have hp := Real.sqrt_nonneg (2:ℝ)
      constructor <;> nlinarith
    rw [h]
    decide
  | succ N ih =>
    have hi : Finset.Icc 1 (N+1) = insert (N+1) (Finset.Icc 1 N) := by
      ext k
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    have hs : N+1 ∉ (Finset.Icc 1 N).filter (fun k => binaryPrefix k % 2 = 1) := by simp
    rw [weight_div (binaryPrefix (N+1)),prefix_div,ih,hi,Finset.filter_insert]
    by_cases h : binaryPrefix (N+1)%2=1
    · simp [h,Finset.card_insert_of_notMem hs]
      omega
    · have h' : binaryPrefix (N+1)%2=0 := by omega
      simp [h']

private theorem prefix_square_high (N : ℕ) (hN : 1≤N) :
    (binaryPrefix N)^2 / 2^(N+2) = 2^(N-1)-1 := by
  let a := binaryPrefix N
  let x : ℝ := Real.sqrt 2*(2:ℝ)^N
  have hsq : x^2=(2:ℝ)^(2*N+1) := by
    dsimp [x]
    rw [mul_pow, Real.sq_sqrt (by norm_num), Nat.mul_comm 2 N, pow_succ (2:ℝ) (N*2),
      pow_mul (2:ℝ) N 2, mul_comm 2]
  have ha : (a:ℝ) ≤ x := Nat.floor_le (show 0 ≤ x by dsimp [x]; positivity)
  have hd : x < a+1 := Nat.lt_floor_add_one x
  have hlt : (a:ℝ) < x := by
    refine lt_of_le_of_ne ha ?_
    intro he
    have hnow : Real.sqrt 2 = ((a:ℚ)/(2:ℚ)^N:ℚ) := by
      push_cast
      apply (eq_div_iff (by positivity : (2:ℝ)^N ≠ 0)).2
      exact he.symm
    exact irrational_sqrt_two ⟨_,hnow.symm⟩
  have hx : 0 < x := by dsimp [x]; positivity
  have ha0 : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have hslo : a^2 < (2:ℕ)^(2*N+1) := by
    have h : (a:ℝ)^2 < (2:ℝ)^(2*N+1) := by
      rw [← hsq]
      exact pow_lt_pow_left₀ hlt ha0 (by decide)
    exact_mod_cast h
  have hshi : (2:ℕ)^(2*N+1) ≤ a^2+2^(N+2) := by
    have hs : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num), Real.sqrt_nonneg (2:ℝ)]
    have hu : 2*x < (2:ℝ)^(N+2) := by
      rw [pow_add]
      have := mul_lt_mul_of_pos_right hs (show (0:ℝ)<2^N by positivity)
      dsimp [x]
      nlinarith only [this]
    have h := mul_le_mul_of_nonneg_right (show x-(a:ℝ) ≤ 1 by linarith) (show 0 ≤ x+(a:ℝ) by positivity)
    have hh : (2:ℝ)^(2*N+1) ≤ (a:ℝ)^2+2^(N+2) := by
      rw [← hsq]
      nlinarith only [h,hu,ha]
    exact_mod_cast hh
  have he : (2:ℕ)^(2*N+1)=2^(N-1)*2^(N+2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [he] at hslo hshi
  have hp : 0 < (2:ℕ)^(N+2) := by positivity
  have ht : 0 < (2:ℕ)^(N-1) := by positivity
  change a^2 / 2^(N+2) = 2^(N-1)-1
  apply le_antisymm
  · have h := (Nat.div_lt_iff_lt_mul hp).2 hslo
    omega
  · apply (Nat.le_div_iff_mul_le hp).2
    obtain ⟨d,hh⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [hh] at hshi
    rw [hh, Nat.succ_sub_one]
    rw [Nat.succ_mul] at hshi
    omega

theorem target_bound : B24NormalBaileyCrandallSqrt2Bound (1/2) := by
  refine ⟨1/3,by norm_num,8,?_⟩
  intro N hN
  let t := ((Finset.Icc 1 N).filter fun k => binaryPrefix k % 2 = 1).card
  change (1/3:ℝ) * (N:ℝ)^(1/2:ℝ) ≤ (t:ℝ)
  have hw : N-1 ≤ (t+1)^2 := by
    have h := weight_div_pow ((binaryPrefix N)^2) (N+2)
    rw [prefix_square_high N (by omega),weight_run] at h
    refine h.trans ?_
    simpa only [pow_two,prefix_weight N] using weight_mul_le (binaryPrefix N) (binaryPrefix N)
  have ht : 1 ≤ t := by
    by_contra! h
    have ht0 : t=0 := by omega
    simp [ht0] at hw
    omega
  have h1 : (N:ℝ)-1 ≤ ((t:ℝ)+1)^2 := by
    have h : ((N-1:ℕ):ℝ) ≤ ((t:ℝ)+1)^2 := by exact_mod_cast hw
    rwa [Nat.cast_sub (show 1≤N by omega),Nat.cast_one] at h
  have h2 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h3 : (2:ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have h4 : ((t:ℝ)+1)^2 ≤ (2*(t:ℝ))^2 := by gcongr <;> linarith
  rw [← Real.sqrt_eq_rpow]
  have hs := Real.sq_sqrt (show (0:ℝ)≤N by positivity)
  have htSq : (N:ℝ) ≤ (3*(t:ℝ))^2 := by nlinarith only [h1,h3,h4,sq_nonneg (t:ℝ)]
  have hfin : Real.sqrt (N:ℝ) ≤ 3*(t:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rwa [hs]
  linarith only [hfin]

#print axioms target_bound

end SharpBounds

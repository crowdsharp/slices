/-
Copyright (c) 2026 Gershon Bialer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries

/-!
# Rectangular partial sums of a Dirichlet convolution

This file records the finite hyperbola reindex used in the corrected
Ramaré--Zúñiga Mertens argument.  It is purely algebraic: summing a Dirichlet
convolution through `N` and opening each divisor antidiagonal gives the
rectangle of positive pairs `(d,m)` with `d*m <= N`.
-/

namespace MathExtras.RamareMertens2025

open Finset
open scoped ArithmeticFunction

/-- The exact rectangular reindex

`sum_{n<=N} (f*g)(n) = sum_{d<=N} f(d) sum_{m<=N/d} g(m)`.

The endpoint convention excludes zero on both sides.  No analytic input is
used. -/
theorem sum_Icc_dirichletConvolution_eq_rectangular
    (f g : ArithmeticFunction ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (f * g) n) =
      ∑ d ∈ Finset.Icc 1 N, f d *
        ∑ m ∈ Finset.Icc 1 (N / d), g m := by
  classical
  simp_rw [ArithmeticFunction.mul_apply]
  rw [Finset.sum_sigma' (Finset.Icc 1 N)
      (fun n => n.divisorsAntidiagonal)
      (fun _n dm => f dm.1 * g dm.2)]
  let U : Finset (Sigma fun _d : ℕ => ℕ) :=
    (Finset.Icc 1 N).sigma (fun d => Finset.Icc 1 (N / d))
  have hreindex :
      (∑ x ∈ (Finset.Icc 1 N).sigma
          (fun n => n.divisorsAntidiagonal),
          f x.2.1 * g x.2.2) =
        ∑ y ∈ U, f y.1 * g y.2 := by
    refine Finset.sum_bij (fun x _hx => ⟨x.2.1, x.2.2⟩) ?_ ?_ ?_ ?_
    · intro x hx
      rcases x with ⟨n, dm⟩
      simp only [U, Finset.mem_sigma, Finset.mem_Icc] at hx ⊢
      rcases hx with ⟨⟨hn1, hnN⟩, hdm⟩
      have hprod : dm.1 * dm.2 = n :=
        (Nat.mem_divisorsAntidiagonal.mp hdm).1
      have hd0 : dm.1 ≠ 0 :=
        Nat.left_ne_zero_of_mem_divisorsAntidiagonal hdm
      have hm0 : dm.2 ≠ 0 :=
        Nat.right_ne_zero_of_mem_divisorsAntidiagonal hdm
      have hd1 : 1 ≤ dm.1 := Nat.one_le_iff_ne_zero.mpr hd0
      have hm1 : 1 ≤ dm.2 := Nat.one_le_iff_ne_zero.mpr hm0
      have hdmem : dm.1 ∈ n.divisors :=
        Nat.fst_mem_divisors_of_mem_antidiagonal hdm
      have hdN : dm.1 ≤ N := (Nat.divisor_le hdmem).trans hnN
      have hmNdiv : dm.2 ≤ N / dm.1 :=
        (Nat.le_div_iff_mul_le hd1).2 (by
          rw [Nat.mul_comm, hprod]
          exact hnN)
      exact ⟨⟨hd1, hdN⟩, hm1, hmNdiv⟩
    · intro x₁ hx₁ x₂ hx₂ hmap
      rcases x₁ with ⟨n₁, dm₁⟩
      rcases x₂ with ⟨n₂, dm₂⟩
      have hdm : dm₁ = dm₂ := by
        cases dm₁
        cases dm₂
        simpa using hmap
      subst dm₂
      simp only [Finset.mem_sigma] at hx₁ hx₂
      have hprod₁ : dm₁.1 * dm₁.2 = n₁ :=
        (Nat.mem_divisorsAntidiagonal.mp hx₁.2).1
      have hprod₂ : dm₁.1 * dm₁.2 = n₂ :=
        (Nat.mem_divisorsAntidiagonal.mp hx₂.2).1
      subst n₁
      subst n₂
      rfl
    · intro y hy
      rcases y with ⟨d, m⟩
      simp only [U, Finset.mem_sigma, Finset.mem_Icc] at hy
      rcases hy with ⟨⟨hd1, hdN⟩, hm1, hmNdiv⟩
      have hd0 : d ≠ 0 := Nat.one_le_iff_ne_zero.mp hd1
      have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm1
      have hprodN : d * m ≤ N := by
        have := (Nat.le_div_iff_mul_le hd1).1 hmNdiv
        simpa [Nat.mul_comm] using this
      have hprod1 : 1 ≤ d * m := by
        simpa using Nat.mul_le_mul hd1 hm1
      refine ⟨⟨d * m, (d, m)⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨hprod1, hprodN⟩,
        Nat.mem_divisorsAntidiagonal.mpr
          ⟨rfl, Nat.mul_ne_zero hd0 hm0⟩⟩
    · intro x _hx
      rfl
  rw [hreindex]
  rw [show
      (∑ d ∈ Finset.Icc 1 N, f d *
          ∑ m ∈ Finset.Icc 1 (N / d), g m) =
        ∑ d ∈ Finset.Icc 1 N,
          ∑ m ∈ Finset.Icc 1 (N / d), f d * g m by
      apply Finset.sum_congr rfl
      intro d _hd
      rw [Finset.mul_sum]]
  rw [Finset.sum_sigma' (Finset.Icc 1 N)
      (fun d => Finset.Icc 1 (N / d))
      (fun d m => f d * g m)]



end MathExtras.RamareMertens2025

open Finset Filter
open scoped ArithmeticFunction Topology
namespace HardyLittlewoodModFour

private def chi (n : ℕ) : ℝ := (ZMod.χ₄ (n : ZMod 4) : ℤ)

private theorem chi_eq (n : ℕ) :
    chi n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  unfold chi
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

private theorem chi_mul (m n : ℕ) : chi (m * n) = chi m * chi n := by
  simp [chi, map_mul]

private theorem chi_abs_le (n : ℕ) : |chi n| ≤ 1 := by
  rw [chi_eq]
  split_ifs <;> norm_num

private theorem chi_prefix (n : ℕ) :
    (∑ i ∈ range n, chi i) = if n % 4 = 2 ∨ n % 4 = 3 then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, chi_eq]
    have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h with h | h | h | h <;>
      (split_ifs <;> first | omega | norm_num)

private theorem chi_shift_prefix (m n : ℕ) :
    |∑ i ∈ range n, chi (m + i)| ≤ 1 := by
  rw [← show ∑ i ∈ Ico m (m + n), chi i = ∑ i ∈ range n, chi (m+i) by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]]
  rw [sum_Ico_eq_sub _ (Nat.le_add_right _ _), chi_prefix, chi_prefix]
  split_ifs <;> norm_num

private theorem weighted_bound (m n : ℕ) (w : ℕ → ℝ)
    (hw : AntitoneOn w {i | m ≤ i})
    (hw0 : ∀ i, m ≤ i → 0 ≤ w i) :
    |∑ i ∈ Ico m n, w i * chi i| ≤ w m := by
  by_cases hmn : m < n
  · rw [sum_Ico_eq_sum_range]
    let N := n - m
    let f : ℕ → ℝ := fun i => w (m+i)
    let g : ℕ → ℝ := fun i => chi (m+i)
    change |∑ i ∈ range N, f i * g i| ≤ f 0
    have hf : Antitone f := fun a b hab => hw (Nat.le_add_right ..)
      (Nat.le_add_right ..) (Nat.add_le_add_left hab _)
    have hf0 (i : ℕ) : 0 ≤ f i := hw0 _ (Nat.le_add_right ..)
    simp_rw [← smul_eq_mul]
    rw [Finset.sum_range_by_parts f g]
    simp_rw [smul_eq_mul]
    calc
      _ ≤ |f (N - 1) * ∑ i ∈ range N, g i| +
          |∑ i ∈ range (N - 1), (f (i + 1) - f i) * ∑ j ∈ range (i + 1), g j| :=
        abs_sub _ _
      _ ≤ f (N - 1) + ∑ i ∈ range (N - 1), (f i - f (i + 1)) := by
        gcongr
        · rw [abs_mul, abs_of_nonneg (hf0 _)]
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (chi_shift_prefix m N) (hf0 _)
        · refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
          rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hf (Nat.le_succ i)))]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (chi_shift_prefix m (i + 1))
            (sub_nonneg.mpr (hf (Nat.le_succ i)))
      _ = f 0 := by
        simp_rw [← neg_sub (f (_ + 1)) (f _), sum_neg_distrib, sum_range_sub]
        ring
  · rw [Ico_eq_empty hmn]
    simpa using hw0 m le_rfl

private noncomputable def Q (N : ℕ) : ℝ := ∑ i ∈ Icc 1 N, chi i / i

private theorem Q_tail {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    |Q N - Q M| ≤ 1 / ((M : ℝ) + 1) := by
  have h₁ : Icc 1 N = Ico 1 (N + 1) := by ext; simp
  have h₂ : Icc 1 M = Ico 1 (M + 1) := by ext; simp
  unfold Q
  rw [h₁, h₂, ← sum_Ico_consecutive _ (show 1 ≤ M + 1 by omega) (by omega : M + 1 ≤ N + 1)]
  rw [add_sub_cancel_left]
  have h := weighted_bound (M + 1) (N + 1) (fun i => 1 / (i : ℝ))
    (by
      intro a ha b hb hab
      exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < a from lt_of_lt_of_le (by omega : 0 < M + 1) ha)) (by exact_mod_cast hab))
    (by intro i hi; positivity)
  simpa only [one_div, inv_mul_eq_div, Nat.cast_add, Nat.cast_one] using h

private theorem Q_lower {N : ℕ} (hN : 1 ≤ N) : (1 : ℝ) / 2 ≤ Q N := by
  have h1 : Q 1 = 1 := by norm_num [Q, chi_eq]
  have h := Q_tail (M := 1) (by decide) hN
  rw [h1] at h
  push_cast at h
  have hh := (abs_le.mp h).1
  linarith

private noncomputable def aFn : ArithmeticFunction ℝ :=
  ⟨fun n => chi n * Λ n / n, by simp⟩

private noncomputable def qFn : ArithmeticFunction ℝ :=
  ⟨fun n => chi n / n, by simp⟩

private theorem convolution_at (n : ℕ) :
    (aFn * qFn) n = chi n * (Real.log n / n) := by
  calc
    _ = ∑ dm ∈ n.divisorsAntidiagonal,
          (chi n / n) * (Λ dm.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) dm.2) := by
      rw [ArithmeticFunction.mul_apply]
      apply sum_congr rfl
      intro dm hd
      have hn := (Nat.mem_divisorsAntidiagonal.mp hd).1
      have hm := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hd
      have hm' : 0 < dm.2 := Nat.pos_of_ne_zero hm
      simp only [aFn, qFn, ArithmeticFunction.coe_mk, ← hn, chi_mul, Nat.cast_mul,
        ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hm, ite_false, Nat.cast_one, mul_one]
      ring
    _ = _ := by
      rw [← Finset.mul_sum, ← ArithmeticFunction.mul_apply,
        ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply]
      ring

private theorem convolution_sum (N : ℕ) :
    (∑ d ∈ Icc 1 N, aFn d * Q (N / d)) =
    ∑ d ∈ Icc 1 N, chi d * (Real.log d / d) := by
  have h := MathExtras.RamareMertens2025.sum_Icc_dirichletConvolution_eq_rectangular aFn qFn N
  simp only [convolution_at] at h
  simpa only [Q, qFn, ArithmeticFunction.coe_mk] using h.symm

private theorem log_weight_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) / n := by
  cases n with
  | zero => simp
  | succ n => exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)) (by positivity)

private theorem log_weight_le_one (n : ℕ) : Real.log (n : ℝ) / n ≤ 1 := by
  cases n with
  | zero => simp
  | succ n =>
    apply (div_le_iff₀ (by positivity)).mpr
    have h := Real.log_le_sub_one_of_pos (show 0 < ((n + 1 : ℕ) : ℝ) by positivity)
    rw [one_mul]
    linarith

private theorem log_head_bound (n : ℕ) :
    |chi n * (Real.log (n : ℝ) / n)| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (log_weight_nonneg n)]
  exact (mul_le_mul_of_nonneg_right (chi_abs_le n) (log_weight_nonneg n)).trans
    (by simpa only [one_mul] using log_weight_le_one n)

private theorem twisted_log_bound (N : ℕ) :
    |∑ d ∈ Icc 1 N, chi d * (Real.log d / d)| ≤ 4 := by
  let f : ℕ → ℝ := fun n => chi n * (Real.log n / n)
  by_cases h : N + 1 < 3
  · calc
      _ ≤ ∑ d ∈ Icc 1 N, |f d| := abs_sum_le_sum_abs .. 
      _ ≤ ∑ _d ∈ Icc 1 N, (1 : ℝ) := sum_le_sum fun d _ => log_head_bound d
      _ ≤ 4 := by simp; exact_mod_cast (show N ≤ 4 by omega)
  · have hc : Icc 1 N = Ico 1 (N + 1) := by ext; simp
    have hhead : |∑ d ∈ Ico 1 3, f d| ≤ 2 :=
      (abs_sum_le_sum_abs ..).trans (by
        calc
          _ ≤ ∑ _d ∈ Ico 1 3, (1 : ℝ) := sum_le_sum fun d _ => log_head_bound d
          _ = 2 := by simp)
    have htail := weighted_bound 3 (N + 1) (fun n => Real.log (n : ℝ) / n)
      (by
        intro a ha b hb hab
        exact Real.log_div_self_antitoneOn
          (Real.exp_one_lt_three.le.trans (by exact_mod_cast ha))
          (Real.exp_one_lt_three.le.trans (by exact_mod_cast hb))
          (by exact_mod_cast hab))
      (fun d _ => log_weight_nonneg d)
    have htf : |∑ d ∈ Ico 3 (N + 1), f d| ≤ Real.log (3 : ℝ) / 3 := by
      simpa only [f, mul_comm _ (chi _), Nat.cast_ofNat] using htail
    change |∑ d ∈ Icc 1 N, f d| ≤ 4
    rw [hc, ← sum_Ico_consecutive _ (by decide : 1 ≤ 3) (by omega : 3 ≤ N + 1)]
    have hb := (abs_add_le (∑ d ∈ Ico 1 3, f d) (∑ d ∈ Ico 3 (N + 1), f d)).trans
      (add_le_add hhead (htf.trans (log_weight_le_one 3)))
    linarith

private noncomputable def A (N : ℕ) : ℝ := ∑ d ∈ Icc 1 N, aFn d

/-- The finite convolution differs from Q(N) A(N) by a uniformly bounded sum.
    Each Q-tail contributes at most d/N, and Chebyshev bounds the sum of Λ. -/
private theorem A_bound (N : ℕ) : |A N| ≤ 2 * (4 + 2 * (Real.log 4 + 4)) := by
  have hC : 0 ≤ Real.log 4 + 4 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    linarith
  by_cases hN : 1 ≤ N
  · have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
    let B := ∑ d ∈ Icc 1 N, aFn d * Q (N / d)
    let C := Real.log 4 + 4
    have hB : |B| ≤ 4 := by simpa only [B, convolution_sum] using twisted_log_bound N
    have hΛ : (∑ d ∈ Icc 1 N, Λ d) ≤ C * ((N : ℝ) + 1) := by
      have h := Chebyshev.sum_range_vonMangoldt_le (N + 1)
      have heq : Icc 1 N = Ico 1 (N + 1) := by ext; simp
      have hsum := sum_Ico_eq_sub (fun n => Λ n) (by omega : 1 ≤ N + 1)
      simpa only [heq, hsum, sum_range_one, ArithmeticFunction.map_zero,
        sub_zero, Nat.cast_add, Nat.cast_one, C] using h
    have herr : |A N * Q N - B| ≤ 2 * C := by
      simp only [A, B, sum_mul, ← sum_sub_distrib, ← mul_sub]
      calc
        _ ≤ ∑ d ∈ Icc 1 N, |aFn d * (Q N - Q (N / d))| := abs_sum_le_sum_abs ..
        _ ≤ ∑ d ∈ Icc 1 N, Λ d / N := by
          apply sum_le_sum
          intro d hd
          rcases mem_Icc.mp hd with ⟨hd, hdN⟩
          have hdpos : 0 < (d : ℝ) := by exact_mod_cast hd
          have hdiv : 1 ≤ N / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa)
          have hrat : 1 / ((↑(N / d) : ℝ) + 1) ≤ (d : ℝ) / N := by
            apply (div_le_div_iff₀ (by positivity) hNpos).mpr
            have hv : (N : ℝ) ≤ d * (↑(N / d) + 1) := by
              exact_mod_cast (Nat.lt_mul_div_succ N (by omega : 0 < d)).le
            simpa only [one_mul] using hv
          have hdiff := (Q_tail hdiv (Nat.div_le_self ..)).trans hrat
          have ha : |aFn d| ≤ Λ d / d := by
            change |chi d * Λ d / (d : ℝ)| ≤ _
            rw [abs_div, abs_mul, abs_of_nonneg hdpos.le,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact div_le_div_of_nonneg_right
              (by simpa only [one_mul] using
                mul_le_mul_of_nonneg_right (chi_abs_le d) ArithmeticFunction.vonMangoldt_nonneg)
              hdpos.le
          rw [abs_mul]
          calc
            _ ≤ (Λ d / d) * ((d : ℝ) / N) :=
              mul_le_mul ha hdiff (abs_nonneg _) (by positivity)
            _ = _ := by field_simp
        _ ≤ 2 * C := by
          rw [← sum_div]
          apply (div_le_iff₀ hNpos).mpr
          exact hΛ.trans (by
            have hNN : (1 : ℝ) ≤ N := by exact_mod_cast hN
            calc
              C * ((N : ℝ) + 1) ≤ C * ((N : ℝ) + N) :=
                mul_le_mul_of_nonneg_left (by linarith) hC
              _ = _ := by ring)
    have hQ := Q_lower hN
    have hAQ : |A N| * (1 / 2) ≤ 4 + 2 * C := by
      calc
        _ ≤ |A N| * Q N := mul_le_mul_of_nonneg_left hQ (abs_nonneg _)
        _ = |A N * Q N| := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ Q N)]
        _ ≤ |A N * Q N - B| + |B| := by
          simpa only [sub_add_cancel] using abs_add_le (A N * Q N - B) B
        _ ≤ _ := by linarith
    dsimp [C] at hAQ
    linarith
  · have he : N = 0 := by omega
    subst N
    have hc : Icc 1 0 = ∅ := by decide
    simp only [A, hc, sum_empty, abs_zero]
    linarith

private theorem aFn_prefix (N : ℕ) :
    ‖∑ d ∈ range N, aFn d‖ ≤ 2 * (4 + 2 * (Real.log 4 + 4)) := by
  have h0 : aFn 0 = 0 := aFn.map_zero
  cases N with
  | zero =>
    have h := A_bound 0
    simpa [A, show Icc 1 0 = ∅ by decide] using h
  | succ N =>
    have h : Icc 1 N = Ico 1 (N + 1) := by ext; simp
    have hsum := sum_Ico_eq_sub (fun d => aFn d) (by omega : 1 ≤ N + 1)
    simpa only [A, h, hsum, sum_range_one, h0, sub_zero, Real.norm_eq_abs, Nat.succ_eq_add_one]
      using A_bound N

private noncomputable def wlog (n : ℕ) : ℝ := (Real.log ((max 2 n : ℕ) : ℝ))⁻¹

private theorem wlog_antitone : Antitone wlog := by
  intro a b hab
  change (Real.log ((max 2 b : ℕ) : ℝ))⁻¹ ≤ (Real.log ((max 2 a : ℕ) : ℝ))⁻¹
  apply inv_anti₀ (Real.log_pos (by exact_mod_cast (show 1 < max 2 a by omega)))
  exact Real.log_le_log (by positivity) (by exact_mod_cast max_le_max_left 2 hab)

private theorem wlog_tendsto : Tendsto wlog atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => (max 2 n : ℕ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right ..) tendsto_id
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h₁))

private noncomputable def mangoldtLog (n : ℕ) : ℝ := wlog n * aFn n

private theorem mangoldtLog_cauchy :
    CauchySeq (fun N => ∑ n ∈ range N, mangoldtLog n) := by
  exact wlog_antitone.cauchySeq_series_mul_of_tendsto_zero_of_bounded wlog_tendsto aFn_prefix

private noncomputable def primePart (n : ℕ) : ℝ := if n.Prime then chi n / n else 0

private theorem mangoldtLog_prime {p : ℕ} (hp : p.Prime) : mangoldtLog p = chi p / p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hl := (Real.log_pos hp1).ne'
  simp only [mangoldtLog, wlog, max_eq_right hp.two_le, aFn, ArithmeticFunction.coe_mk,
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  field_simp

private theorem wlog_le_two (n : ℕ) : wlog n ≤ 2 := by
  apply (wlog_antitone (Nat.zero_le n)).trans
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith
  change (Real.log 2)⁻¹ ≤ 2
  simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hlog

/- The following prime-power summability proof is adapted from Michael Stoll's
   Mathlib.NumberTheory.LSeries.PrimesInAP (Apache 2.0, copyright 2024).
   It uses the unrestricted majorant, so Dirichlet L-series are unnecessary. -/
open ArithmeticFunction
private noncomputable def F₀ (n : ℕ) : ℝ := (if n.Prime then 0 else vonMangoldt n) / n

private noncomputable def F' (pk : Nat.Primes × ℕ) : ℝ := F₀ (pk.1 ^ (pk.2 + 1))

private noncomputable def F'' : Nat.Primes × ℕ → ℝ := F' ∘ (Prod.map _root_.id (· + 1))

private lemma F''_le (p : Nat.Primes) (k : ℕ) : F'' (p, k) ≤ 2 * (p : ℝ)⁻¹ ^ (k + 3 / 2 : ℝ) :=
  calc _
    _ = Real.log p * (p : ℝ)⁻¹ ^ (k + 2) := by
      simp only [F'', Function.comp_apply, F', F₀, Prod.map_apply, id_eq, le_add_iff_nonneg_left,
        zero_le, Nat.Prime.not_prime_pow, ↓reduceIte, vonMangoldt_apply_prime p.prop,
        vonMangoldt_apply_pow (Nat.zero_ne_add_one _).symm, Nat.cast_pow, div_eq_mul_inv,
        inv_pow (p : ℝ) (k + 2)]
    _ ≤ (p : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) * (p : ℝ)⁻¹ ^ (k + 2) :=
        mul_le_mul_of_nonneg_right (Real.log_le_rpow_div p.val.cast_nonneg one_half_pos)
          (pow_nonneg (inv_nonneg_of_nonneg (Nat.cast_nonneg ↑p)) (k + 2))
    _ = 2 * (p : ℝ)⁻¹ ^ (-1 / 2 : ℝ) * (p : ℝ)⁻¹ ^ (k + 2) := by
      simp only [← div_mul, div_one, mul_comm, neg_div, Real.inv_rpow p.val.cast_nonneg,
        ← Real.rpow_neg p.val.cast_nonneg, neg_neg]
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_natCast,
        ← Real.rpow_add <| by have := p.prop.pos; positivity, Nat.cast_add, Nat.cast_two,
        add_comm, add_assoc]
      norm_num

open Nat.Primes

private lemma summable_F'' : Summable F'' := by
  have hp₀ (p : Nat.Primes) : 0 < (p : ℝ)⁻¹ := inv_pos_of_pos (Nat.cast_pos.mpr p.prop.pos)
  have hp₁ (p : Nat.Primes) : (p : ℝ)⁻¹ < 1 :=
    (inv_lt_one₀ <| mod_cast p.prop.pos).mpr <| Nat.one_lt_cast.mpr p.prop.one_lt
  suffices Summable fun (pk : Nat.Primes × ℕ) ↦ (pk.1 : ℝ)⁻¹ ^ (pk.2 + 3 / 2 : ℝ) by
    refine (Summable.mul_left 2 this).of_nonneg_of_le (fun pk ↦ ?_) (fun pk ↦ F''_le pk.1 pk.2)
    simp only [F'', Function.comp_apply, F', F₀, Prod.map_fst, id_eq, Prod.map_snd, Nat.cast_pow]
    positivity [vonMangoldt_nonneg (n := (pk.1 : ℕ) ^ (pk.2 + 2))]
  conv => enter [1, pk]; rw [Real.rpow_add <| hp₀ pk.1, Real.rpow_natCast]
  refine (summable_prod_of_nonneg (fun _ ↦ by positivity)).mpr ⟨(fun p ↦ ?_), ?_⟩
  · dsimp only -- otherwise the `exact` below times out
    exact Summable.mul_right _ <| summable_geometric_of_lt_one (hp₀ p).le (hp₁ p)
  · dsimp only
    conv => enter [1, p]; rw [tsum_mul_right, tsum_geometric_of_lt_one (hp₀ p).le (hp₁ p)]
    refine (summable_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).mul_left 2
      |>.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
    · positivity [sub_pos.mpr (hp₁ p)]
    · rw [Real.inv_rpow p.val.cast_nonneg, Real.rpow_neg p.val.cast_nonneg]
      gcongr
      rw [inv_le_comm₀ (sub_pos.mpr (hp₁ p)) zero_lt_two, le_sub_comm,
        show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, inv_le_inv₀ (mod_cast p.prop.pos) zero_lt_two]
      exact Nat.ofNat_le_cast.mpr p.prop.two_le

private theorem summable_nonprime_mangoldt : Summable F₀ := by
  have hF₀ (p : Nat.Primes) : F₀ p.val = 0 := by
    simp only [p.prop, ↓reduceIte, zero_div, F₀]
  refine (summable_subtype_iff_indicator (s := {n | IsPrimePow n}).mp ?_).congr
      fun n ↦ Set.indicator_apply_eq_self.mpr fun (hn : ¬ IsPrimePow n) ↦ ?_
  swap
  · simp +contextual only [div_eq_zero_iff, ite_eq_left_iff, vonMangoldt_eq_zero_iff, hn,
      not_false_eq_true, implies_true, Nat.cast_eq_zero, true_or, F₀]
  have hFF' :
      F₀ ∘ Subtype.val (p := fun n ↦ n ∈ {n | IsPrimePow n}) = F' ∘ ⇑prodNatEquiv.symm := by
    refine (Equiv.eq_comp_symm prodNatEquiv (F₀ ∘ Subtype.val) F').mpr ?_
    ext1 n
    simp only [Function.comp_apply, F']
    congr
  rw [hFF']
  refine (Nat.Primes.prodNatEquiv.symm.summable_iff (f := F')).mpr ?_
  have hF'₀ (p : Nat.Primes) : F' (p, 0) = 0 := by simp only [zero_add, pow_one, hF₀, F']
  have hF'₁ : F'' = F' ∘ (Prod.map _root_.id (· + 1)) := by
    ext1
    simp only [Function.comp_apply, Prod.map_fst, id_eq, Prod.map_snd, F'', F']
  refine (Function.Injective.summable_iff ?_ fun u hu ↦ ?_).mp <| hF'₁ ▸ summable_F''
  · exact Function.Injective.prodMap (fun ⦃a₁ a₂⦄ a ↦ a) <| add_left_injective 1
  · simp only [Set.range_prodMap, Set.range_id, Set.mem_prod, Set.mem_univ, Set.mem_range,
      Nat.exists_add_one_eq, true_and, not_lt, nonpos_iff_eq_zero] at hu
    rw [← hF'₀ u.1, ← hu]

private theorem higher_powers_summable : Summable (fun n => mangoldtLog n - primePart n) := by
  have hm : Summable (fun n : ℕ => (if n.Prime then 0 else Λ n) / n) :=
    summable_nonprime_mangoldt
  apply Summable.of_norm_bounded (hm.mul_left 2)
  intro n
  by_cases hp : n.Prime
  · simp [primePart, hp, mangoldtLog_prime hp]
  · simp only [primePart, hp, ite_false, sub_zero, mangoldtLog, aFn,
      ArithmeticFunction.coe_mk, Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n),
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hw : 0 ≤ wlog n := inv_nonneg.mpr <| Real.log_nonneg
      (by exact_mod_cast (show 1 ≤ max 2 n by omega))
    rw [abs_of_nonneg hw]
    have hΛ : 0 ≤ Λ n / n := by positivity
    calc
      _ ≤ wlog n * (Λ n / n) := by
        apply mul_le_mul_of_nonneg_left _ hw
        exact div_le_div_of_nonneg_right
          (by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (chi_abs_le n) (ArithmeticFunction.vonMangoldt_nonneg (n := n)))
          (by positivity)
      _ ≤ 2 * (Λ n / n) := mul_le_mul_of_nonneg_right (wlog_le_two n) hΛ

private theorem primePart_cauchy :
    CauchySeq (fun N => ∑ n ∈ range N, primePart n) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete mangoldtLog_cauchy
  have hpow := higher_powers_summable.hasSum.tendsto_sum_nat
  simpa only [sum_sub_distrib, sub_sub_cancel] using (hL.sub hpow).cauchySeq

private noncomputable def factor (p : ℕ) : ℝ :=
  1 - (if p % 4 = 1 then (1 : ℝ) else -1) / ((p : ℝ) - 1)

private theorem factor_pos {p : ℕ} (hp : 3 ≤ p) : 0 < factor p := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : 0 < (p : ℝ) - 1 := by linarith
  unfold factor
  apply sub_pos.mpr
  rw [div_lt_iff₀ hd]
  split_ifs <;> linarith

private theorem chi_prime {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    chi p = if p % 4 = 1 then 1 else -1 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  rw [chi_eq, ite_eq_right (by omega)]

private theorem log_error {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    |Real.log (factor p) + chi p / p| ≤ 6 / (p : ℝ)^2 := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast h3
  have h0 : 0 < (p : ℝ) := by positivity
  have h1 : 0 < (p : ℝ) - 1 := by linarith
  have h2 : 0 < (p : ℝ) - 2 := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos (factor_pos h3)
  have hu := Real.log_le_sub_one_of_pos (factor_pos h3)
  rw [chi_prime hp h3]
  by_cases hm : p % 4 = 1
  · have he : factor p = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
      rw [factor, ite_eq_left hm]
      field_simp
      ring
    rw [ite_eq_left hm]
    apply abs_le.mpr
    constructor
    · have hl' : -(1 / ((p : ℝ) - 2)) ≤ Real.log (factor p) := by
        have h : 1 - (factor p)⁻¹ = -(1 / ((p : ℝ) - 2)) := by
          rw [he, inv_div]
          field_simp
          ring
        rwa [h] at hl
      have hb : 1 / ((p : ℝ) - 2) - 1 / p ≤ 6 / (p : ℝ)^2 := by
        field_simp
        nlinarith
      linarith
    · have hu' : Real.log (factor p) ≤ -(1 / ((p : ℝ) - 1)) := by
        have h : factor p - 1 = -(1 / ((p : ℝ) - 1)) := by
          rw [he]
          field_simp
          ring
        rwa [h] at hu
      have hb := one_div_le_one_div_of_le h1 (show (p : ℝ) - 1 ≤ p by linarith)
      have hn : 0 ≤ (6 : ℝ) / (p : ℝ)^2 := by positivity
      linarith
  · have he : factor p = (p : ℝ) / ((p : ℝ) - 1) := by
      rw [factor, ite_eq_right hm]
      field_simp
      ring
    rw [ite_eq_right hm, neg_div, ← sub_eq_add_neg]
    apply abs_le.mpr
    constructor
    · have hl' : 1 / (p : ℝ) ≤ Real.log (factor p) := by
        have h : 1 - (factor p)⁻¹ = 1 / (p : ℝ) := by
          rw [he, inv_div]
          field_simp
          ring
        rwa [h] at hl
      have hn : 0 ≤ (6 : ℝ) / (p : ℝ)^2 := by positivity
      linarith
    · have hu' : Real.log (factor p) ≤ 1 / ((p : ℝ) - 1) := by
        have h : factor p - 1 = 1 / ((p : ℝ) - 1) := by
          rw [he]
          field_simp
          ring
        rwa [h] at hu
      have hb : 1 / ((p : ℝ) - 1) - 1 / p ≤ 6 / (p : ℝ)^2 := by
        field_simp
        nlinarith
      linarith

private noncomputable def correction (n : ℕ) : ℝ :=
  if 3 ≤ n ∧ n.Prime then Real.log (factor n) + chi n / n else 0

/-- After subtracting the linear prime term, the logarithms have a p-series majorant. -/
private theorem correction_summable : Summable correction := by
  apply Summable.of_norm_bounded ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (6 : ℝ))
  intro n
  rw [Real.norm_eq_abs]
  by_cases h : 3 ≤ n ∧ n.Prime
  · simpa only [correction, ite_eq_left h, mul_one_div] using log_error h.2 h.1
  · simp only [correction, ite_eq_right h, abs_zero]
    positivity

private theorem sum_log_eq (N : ℕ) :
    Real.log (∏ p ∈ (Icc 3 N).filter Nat.Prime, factor p) =
      (∑ n ∈ range (N + 1), correction n) - ∑ n ∈ range (N + 1), primePart n := by
  rw [Real.log_prod (fun _ hp => (factor_pos (mem_Icc.mp (mem_filter.mp hp).1).1).ne'),
    ← sum_sub_distrib]
  calc
    _ = ∑ n ∈ (Icc 3 N).filter Nat.Prime, (correction n - primePart n) := by
      refine sum_congr rfl fun n hn => ?_
      have h := mem_filter.mp hn
      have h3 := (mem_Icc.mp h.1).1
      rw [correction, ite_eq_left ⟨h3, h.2⟩, primePart, ite_eq_left h.2, add_sub_cancel_right]
    _ = _ := by
      refine sum_subset (fun n hn => mem_range.mpr (by
        have := (mem_Icc.mp (mem_filter.mp hn).1).2
        omega)) ?_
      intro n hn hn'
      have hN : n ≤ N := by have := mem_range.mp hn; omega
      have hnot : ¬(3 ≤ n ∧ n.Prime) :=
        fun h => hn' (mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1,hN⟩,h.2⟩)
      simp only [correction, ite_eq_right hnot, primePart]
      by_cases hp : n.Prime
      · have h2 : n = 2 := by
          have ht : ¬3 ≤ n := fun h3 => hnot ⟨h3, hp⟩
          have := hp.two_le
          omega
        subst n
        norm_num [chi_eq]
      · simp [hp]

theorem product_converges :
    ∃ L : ℝ, Tendsto (fun N : ℕ => ∏ p ∈ (Icc 3 N).filter Nat.Prime, factor p)
      atTop (𝓝 L) := by
  obtain ⟨LP, hP⟩ := cauchySeq_tendsto_of_complete primePart_cauchy
  have hlog0 := correction_summable.hasSum.tendsto_sum_nat.sub hP
  have hadd : Tendsto (fun N : ℕ => N + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hlog := (hlog0.comp hadd).congr (fun x => (sum_log_eq x).symm)
  refine ⟨_, (Real.continuous_exp.continuousAt.tendsto.comp hlog).congr fun N => ?_⟩
  exact Real.exp_log (prod_pos fun _ hp => factor_pos (mem_Icc.mp (mem_filter.mp hp).1).1)

end HardyLittlewoodModFour


namespace HardyLittlewoodModFour

/-- Enclose the ordinary prime-ordered product with rational endpoints at any positive width. -/
theorem rational_enclosure {W : ℝ} (hW : 0 < W) :
    ∃ (L : ℝ) (lo hi : ℚ),
      Tendsto (fun N : ℕ => ∏ p ∈ (Icc 3 N).filter Nat.Prime, factor p) atTop (𝓝 L) ∧
      (lo : ℝ) ≤ L ∧ L ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W := by
  obtain ⟨L, hL⟩ := product_converges
  obtain ⟨lo, hlo₁, hlo₂⟩ := exists_rat_btwn (show L - W / 2 < L by linarith)
  obtain ⟨hi, hhi₁, hhi₂⟩ := exists_rat_btwn (show L < L + W / 2 by linarith)
  refine ⟨L, lo, hi, hL, hlo₂.le, hhi₁.le, ?_⟩
  linarith

end HardyLittlewoodModFour

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Landau / Bateman–Horn `n² + 1` prime constant
    `C_L = ∏_{p ≥ 3} (1 - χ₄(p) / (p - 1))` lies in `[a, b]` with `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B19BatemanHornN2plus1WidthBound (W : ℝ) : Prop :=
  ∃ (C_L : ℝ) (lo hi : ℚ),
    Filter.Tendsto
      (fun N : ℕ =>
        ∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime,
          (1 - (if p % 4 = 1 then (1 : ℝ) else -1) / ((p : ℝ) - 1)))
      Filter.atTop (nhds C_L) ∧
    (lo : ℝ) ≤ C_L ∧ C_L ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

end SharpBounds

namespace SharpBounds

theorem batemanHornWidth_of_pos {W : ℝ} (hW : 0 < W) : B19BatemanHornN2plus1WidthBound W :=
  HardyLittlewoodModFour.rational_enclosure hW

theorem target_bound : B19BatemanHornN2plus1WidthBound (1/1000000000000) :=
  batemanHornWidth_of_pos (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

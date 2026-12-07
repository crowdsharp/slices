/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b29-divisor-sum-hyperbola-exact/ (or sharded slices/di/b29-divisor-sum-hyperbola-exact/; exclude .lake/) -/

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- All-`x` explicit Dirichlet hyperbola remainder `|∑_{n ≤ x} d(n) - x(log x + 2γ - 1)| ≤ C · √x`. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∃ γ : ℝ,
    Filter.Tendsto (fun m : ℕ => (∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹) - Real.log (m : ℝ)) Filter.atTop (nhds γ) ∧
    ∀ x : ℕ, 1 ≤ x →
      |(∑ n ∈ Finset.Icc 1 x, (n.divisors.card : ℝ)) - (x : ℝ) * (Real.log (x : ℝ) + 2 * γ - 1)| ≤
        C * Real.sqrt (x : ℝ)

end SharpBounds

namespace SharpBounds
open Finset

private def grid (N A B : ℕ) :=
  ((Icc 1 A) ×ˢ (Icc 1 B)).filter (fun p => p.1 * p.2 ≤ N)

private theorem rows (N A : ℕ) :
    (grid N A N).card = ∑ i ∈ Icc 1 A, N / i := by
  rw [grid, card_filter, sum_product]
  apply sum_congr rfl
  intro i hi
  have hi' := (mem_Icc.mp hi).1
  rw [← card_filter]
  have e : ((Icc 1 N).filter fun j => i*j ≤ N) = Icc 1 (N/i) := by
    ext j
    simp only [mem_filter, mem_Icc]
    rw [Nat.mul_comm i j, ← Nat.le_div_iff_mul_le hi']
    have := Nat.div_le_self N i
    omega
  simp [e]

private theorem transpose (N A B : ℕ) : (grid N A B).card = (grid N B A).card := by
  have he : (grid N A B).image Prod.swap = grid N B A := by
    ext ⟨i,j⟩
    simp [grid, Nat.mul_comm, and_comm, and_left_comm, and_assoc]
  rw [← he, card_image_of_injective _ Prod.swap_injective]

theorem hyperbola (N : ℕ) :
    (∑ i ∈ Icc 1 N, i.divisors.card) + N.sqrt ^ 2 =
       2 * (∑ i ∈ Icc 1 N.sqrt, N / i) := by
  let k := N.sqrt
  have hk : k ≤ N := Nat.sqrt_le_self _
  have hsmall {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) : i*j ≤ N :=
    (Nat.mul_le_mul hi hj).trans (Nat.sqrt_le _)
  have hlarge {i j : ℕ} (hi : k < i) (hj : k < j) : N < i*j :=
    (Nat.lt_succ_sqrt N).trans_le (Nat.mul_le_mul hi hj)
  have hu : grid N k N ∪ grid N N k = grid N N N := by
    ext ⟨i,j⟩
    simp only [grid, mem_union, mem_filter, mem_product, mem_Icc]
    by_cases hi : i ≤ k <;> by_cases hj : j ≤ k <;> grind
  have hx : grid N k N ∩ grid N N k = (Icc 1 k) ×ˢ (Icc 1 k) := by
    ext ⟨i,j⟩
    simp only [grid, mem_inter, mem_filter, mem_product, mem_Icc]
    grind
  have h := card_union_add_card_inter (grid N k N) (grid N N k)
  rw [hu, hx, transpose N N k, rows, rows, card_product] at h
  have hI : Ioc 0 N = Icc 1 N := by ext; simp; omega
  have he := ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div N
  simp only [ArithmeticFunction.sigma_zero_apply, hI] at he
  simpa [he, k, two_mul, pow_two] using h

end SharpBounds

namespace SharpBounds
open Finset

private theorem harmonic_real (m : ℕ) :
    (harmonic m : ℝ) = ∑ i ∈ Icc 1 m, (i : ℝ)⁻¹ := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

private theorem log_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b * (Real.log a - Real.log b) ≤ a - b := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h hb.le
  rw [sub_mul (a/b) 1 b, div_mul_cancel₀ _ hb.ne', one_mul, mul_comm] at hh
  exact hh

private theorem remainder {D H k y γ : ℝ} (hk : 1 ≤ k)
    (hky : k ≤ y) (hyk : y ≤ k + 1)
    (hhlo : γ ≤ H - Real.log k) (hhhi : H - Real.log (k + 1) ≤ γ)
    (hfloorlo : 2*y^2*H ≤ D + k^2 + 2*k)
    (hfloorhi : D + k^2 ≤ 2*y^2*H) :
    |D - y^2 * (2*Real.log y + 2*γ - 1)| ≤ 4*y := by
  have hk0 : 0 < k := by linarith
  have hy0 : 0 < y := hk0.trans_le hky
  have hLog : 0 ≤ Real.log y - Real.log k := sub_nonneg.mpr (Real.log_le_log hk0 hky)
  have hL := log_tangent hy0 hk0
  have hU := log_tangent (show 0 < k+1 by linarith) hy0
  have hL' : y*(Real.log y - Real.log k) ≤ 2*(y-k) := by
    nlinarith only [hL, mul_nonneg (show 0 ≤ 2*k-y by linarith) hLog]
  apply abs_le.mpr
  constructor
  · nlinarith only [hfloorlo, mul_le_mul_of_nonneg_left hhlo (sq_nonneg y),
      mul_le_mul_of_nonneg_left hL' hy0.le,
      mul_nonneg (show 0 ≤ k+1-y by linarith) (show 0 ≤ 3*y-k by linarith), hky]
  · nlinarith only [hfloorhi, mul_le_mul_of_nonneg_left hhhi (sq_nonneg y),
      mul_le_mul_of_nonneg_left hU hy0.le, sq_nonneg (y-k), hy0]

theorem target_bound : target_pred 4 := by
  refine ⟨by norm_num, Real.eulerMascheroniConstant, ?_, ?_⟩
  · simpa only [← harmonic_real] using Real.tendsto_harmonic_sub_log
  intro N hN
  let k := N.sqrt
  let y := Real.sqrt (N : ℝ)
  let H : ℝ := harmonic k
  let F : ℝ := ∑ i ∈ Icc 1 k, ((N/i : ℕ) : ℝ)
  let D : ℝ := ∑ i ∈ Icc 1 N, (i.divisors.card : ℝ)
  have hk : 1 ≤ k := Nat.le_sqrt.mpr (by simpa using hN)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : k ≠ 0 := by omega
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy : y ^ 2 = N := Real.sq_sqrt (by positivity)
  have hky : (k : ℝ) ≤ y := by
    have h : (k : ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
    nlinarith
  have hyk : y ≤ k + 1 := by
    have h : (N : ℝ) < ((k : ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' N
    nlinarith
  have hD : D + (k:ℝ)^2 = 2 * F := by
    dsimp [D, F]
    exact_mod_cast hyperbola N
  have hsum : ∑ i ∈ Icc 1 k, (N:ℝ) / i = N * H := by
    simp only [H, harmonic_real, Finset.mul_sum, div_eq_mul_inv]
  have hFhi : F ≤ N * H := by
    rw [← hsum]
    exact sum_le_sum fun _ _ => Nat.cast_div_le
  have hFlo : N * H ≤ F + k := by
    rw [← hsum]
    have h := sum_le_sum (s := Icc (1:ℕ) k) (g := fun (i : ℕ) => ((N/i : ℕ) : ℝ) + 1)
      (f := fun (i : ℕ) => (N:ℝ)/i) (fun i hi => by
        have hi0 := (mem_Icc.mp hi).1
        have hiR : (0:ℝ) < i := by exact_mod_cast hi0
        apply (div_le_iff₀ hiR).mpr
        have hh := (Nat.lt_mul_div_succ N hi0).le
        rw [mul_comm] at hh
        exact_mod_cast hh)
    simpa [F, sum_add_distrib] using h
  have hlo := (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' k).le
  simp only [Real.eulerMascheroniSeq', hk0, ite_false] at hlo
  have hhi := (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant k).le
  change H - Real.log ((k:ℝ)+1) ≤ _ at hhi
  have ha := remainder (D := D) (H := H) hkR hky hyk hlo hhi (by rw [hy]; linarith) (by rw [hy]; linarith)
  have hlog : Real.log (N : ℝ) = 2 * Real.log y := by rw [← hy, Real.log_pow]; norm_num
  change |D - N * (Real.log (N:ℝ) + 2 * Real.eulerMascheroniConstant - 1)| ≤ 4*y
  rwa [hy, ← hlog] at ha

end SharpBounds

#print axioms SharpBounds.target_bound

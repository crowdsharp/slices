import LargeSieveDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace LargeSieveDag.DualityAdapter
open LargeSieveDag.Specs
open scoped BigOperators ComplexConjugate

private theorem sumToNat {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), f n.toNat) = ∑ n ∈ Finset.Icc 1 N, f n := by
  apply Finset.sum_bij (fun n _ => n.toNat)
  · intro n hn
    have h := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro n hn m hm h
    have h₁ := Finset.mem_Icc.mp hn
    have h₂ := Finset.mem_Icc.mp hm
    omega
  · intro n hn
    have h := Finset.mem_Icc.mp hn
    exact ⟨(n : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_natCast n⟩
  · intros
    rfl

private theorem sumCast {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℤ → M) :
    (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), f n) = ∑ n ∈ Finset.Icc 1 N, f (n : ℤ) := by
  rw [← sumToNat N (fun n : ℕ => f (n : ℤ))]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Int.toNat_of_nonneg (by have := Finset.mem_Icc.mp hn; omega)]

set_option maxHeartbeats 800000 in
private theorem finiteDual {ι κ : Type*} (t : Finset ι) (s : Finset κ) (E : ι → κ → ℂ)
    (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (primal : ∀ c : κ → ℂ, (∑ n ∈ t, ‖∑ r ∈ s, c r * E n r‖ ^ 2) ≤ Δ * ∑ r ∈ s, ‖c r‖ ^ 2)
    (a : ι → ℂ) :
    (∑ r ∈ s, ‖∑ n ∈ t, a n * E n r‖ ^ 2) ≤ Δ * ∑ n ∈ t, ‖a n‖ ^ 2 := by
  let b (r : κ) := ∑ n ∈ t, a n * E n r
  let d (n : ι) := ∑ r ∈ s, conj (b r) * E n r
  let B : ℝ := ∑ r ∈ s, ‖b r‖ ^ 2
  let A : ℝ := ∑ n ∈ t, ‖a n‖ ^ 2
  have hprimal : (∑ n ∈ t, ‖d n‖ ^ 2) ≤ Δ * B := by
    simpa only [d, B, Complex.norm_conj] using primal (fun r => conj (b r))
  have hre : B = ∑ n ∈ t, (a n * d n).re := by
    have hswap : (∑ r ∈ s, b r * conj (b r)) = ∑ n ∈ t, a n * d n := by
      simp only [b, d, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := t)]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro n _
      ring
    simpa only [B, Complex.mul_conj', Complex.re_sum, Complex.ofReal_re, ← Complex.ofReal_pow]
      using congrArg Complex.re hswap
  have hreal : B ≤ ∑ n ∈ t, ‖a n‖ * ‖d n‖ := by
    rw [hre]
    exact Finset.sum_le_sum (fun n _ => by simpa only [norm_mul] using Complex.re_le_norm (a n * d n))
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsq : B ^ 2 ≤ A * (Δ * B) := calc
    _ ≤ (∑ n ∈ t, ‖a n‖ * ‖d n‖)^2 := pow_le_pow_left₀ hB hreal 2
    _ ≤ A * ∑ n ∈ t, ‖d n‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hprimal hA
  change B ≤ Δ * A
  by_cases hzero : B = 0
  · rw [hzero]
    exact mul_nonneg hΔ hA
  have hpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hzero)
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc
    B * B = B ^ 2 := (pow_two B).symm
    _ ≤ A * (Δ * B) := hsq
    _ = B * (Δ * A) := by ring

set_option maxHeartbeats 3200000 in
private theorem dualByInt (N R : ℕ) (α : Fin R → ℝ) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (primal : ∀ c : Fin R → ℂ,
      (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖∑ r : Fin R, c r * eChar ((n : ℝ) * α r)‖ ^ 2) ≤
        Δ * ∑ r : Fin R, ‖c r‖ ^ 2)
    (a : ℕ → ℂ) :
    (∑ r : Fin R, ‖∑ n ∈ Finset.Icc 1 N, a n * eChar ((n : ℝ) * α r)‖ ^ 2) ≤
      Δ * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  let S := Finset.Icc (1 : ℤ) (N : ℤ)
  let F (n : ℤ) (r : Fin R) : ℂ := eChar ((n : ℝ) * α r)
  let c (n : ℤ) : ℂ := a n.toNat
  have h : (∑ r : Fin R, ‖∑ n ∈ S, c n * F n r‖ ^ 2) ≤
      Δ * ∑ n ∈ S, ‖c n‖ ^ 2 :=
    finiteDual S (Finset.univ : Finset (Fin R)) F Δ hΔ primal c
  have hA : (∑ n ∈ S, ‖c n‖ ^ 2) = ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    sumToNat N (fun n => ‖a n‖ ^ 2)
  rw [hA] at h
  have hB (r : Fin R) : (∑ n ∈ S, c n * F n r) =
      ∑ n ∈ Finset.Icc 1 N, a n * eChar ((n : ℝ) * α r) := by
    calc
      _ = ∑ n ∈ Finset.Icc 1 N, c (n : ℤ) * F (n : ℤ) r :=
        sumCast N (fun n : ℤ => c n * F n r)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro n _
        simp only [c, F, Int.toNat_natCast, Int.cast_natCast]
  simpa only [hB] using h

set_option maxHeartbeats 800000 in
theorem duality_adapter_ok : DualityAdapterSpec := by
  unfold DualityAdapterSpec
  intro N R α Δ _ hΔ primal a
  simpa only [eChar, Complex.ofReal_mul] using dualByInt N R α Δ hΔ primal a

#print axioms duality_adapter_ok
end LargeSieveDag.DualityAdapter

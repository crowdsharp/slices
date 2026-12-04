import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace TwinJacobsthal.Pass173
open scoped BigOperators
noncomputable section

/-- The logarithmic mass of the exact integer quotient band. -/
noncomputable def bandMass (N u : ℕ) : ℝ :=
  ∑ p ∈ (N+1).primesBelow.filter (fun p => N/p=u), Real.log p

theorem bandMass_nonneg (N u : ℕ) : 0 ≤ bandMass N u := by
  apply Finset.sum_nonneg
  intro p hp
  have hprime := Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1
  exact Real.log_nonneg (by exact_mod_cast hprime.one_le)

private theorem sum_blocks (f : ℕ → ℝ) (w n : ℕ) :
    (∑ b ∈ Finset.range n, ∑ j ∈ Finset.range w, f (w*b+j)) =
      ∑ i ∈ Finset.range (w*n), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]

/-- The rectangular certificate layout enumerates the indicated quotient
once, so the double sum is exactly the prime sum over those quotients. -/
theorem exact_band_sum (N : ℕ) (err : ℕ → ℝ) :
    (∑ b ∈ Finset.range 256, ∑ j ∈ Finset.range 64,
      let u := 64*b+1+j
      if u < 16384 then err u * bandMass N u else 0) =
    ∑ p ∈ (N+1).primesBelow.filter (fun p => N/p < 16384), err (N/p) * Real.log p := by
  let P := (N+1).primesBelow
  let f (i : ℕ) : ℝ := if i+1 < 16384 then err (i+1) * bandMass N (i+1) else 0
  have he : (∑ b ∈ Finset.range 256, ∑ j ∈ Finset.range 64,
      let u := 64*b+1+j
      if u < 16384 then err u * bandMass N u else 0) =
      ∑ i ∈ Finset.range 16384, f i := by
    rw [← sum_blocks f 64 256]
    simp only [f, Nat.add_right_comm]
  rw [he]
  let I := Finset.range 16384
  have hf := Finset.sum_fiberwise_eq_sum_filter P I (fun p => N/p) (fun p => err (N/p)*Real.log (p:ℝ))
  simp only [I, Finset.mem_range] at hf
  rw [← hf]
  have hb (u : ℕ) :
      (∑ p ∈ P.filter (fun p => N/p=u), err (N/p)*Real.log (p:ℝ)) = err u*bandMass N u := by
    rw [bandMass,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  simp_rw [hb]
  have hzero : bandMass N 0 = 0 := by
    unfold bandMass
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hmem,hquot⟩ := Finset.mem_filter.mp hp
    have hpN : p ≤ N := Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp hmem).1
    have hq : 1 ≤ N/p := (Nat.le_div_iff_mul_le (Nat.prime_of_mem_primesBelow hmem).pos).mpr
      (by simpa using hpN)
    omega
  have hshift := Finset.sum_range_succ' (fun u => err u * bandMass N u) 16383
  rw [hzero,mul_zero,add_zero] at hshift
  rw [hshift,show (16384:ℕ)=16383+1 by rfl,Finset.sum_range_succ]
  have hlast : f 16383 = 0 := by simp [f]
  rw [hlast,add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  simp [f, show i+1 < 16384 by omega]

/-- All remaining prime terms lie below the exact cutoff `N / 16384`. -/
theorem quotient_tail_finset (N : ℕ) :
    (N+1).primesBelow.filter (fun p => 16384 ≤ N/p) =
      (N/16384+1).primesBelow := by
  ext p
  simp only [Finset.mem_filter, Nat.mem_primesBelow,Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨_,hp⟩,hq⟩
    have hm := (Nat.le_div_iff_mul_le hp.pos).mp hq
    exact ⟨(Nat.le_div_iff_mul_le (by decide : 0 < 16384)).mpr (by rwa [Nat.mul_comm]),hp⟩
  · rintro ⟨hpN,hp⟩
    have hm := (Nat.le_div_iff_mul_le (by decide : 0 < 16384)).mp hpN
    exact ⟨⟨hpN.trans (Nat.div_le_self _ _),hp⟩,
      (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [Nat.mul_comm])⟩

end
end TwinJacobsthal.Pass173

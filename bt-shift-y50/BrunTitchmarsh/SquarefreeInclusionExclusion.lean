import BrunTitchmarsh.SquarefreeMobius
import BrunTitchmarsh.DirichletSummatory
import BrunTitchmarsh.RealDiscrepancy
import Mathlib.Data.Real.Sqrt

/-! Exact squarefree inclusion-exclusion, with positive integer and real
cutoffs, connected to the existing wheel-count function N_M.
-/
namespace BrunTitchmarsh
open Finset ArithmeticFunction

/-- Reindex a sum supported on positive squares by their roots. -/
theorem sum_squareLift (f : ArithmeticFunction ℝ) (g : ℕ → ℝ) (N : ℕ) :
    (∑ d ∈ Icc 1 N, squareLift f d * g d) =
      ∑ b ∈ Icc 1 N.sqrt, f b * g (b ^ 2) := by
  classical
  have hfilter : (∑ d ∈ (Icc 1 N).filter IsSquare, squareLift f d * g d) =
      ∑ d ∈ Icc 1 N, squareLift f d * g d := by
    apply sum_subset (filter_subset _ _)
    intro d hd hnot
    have hs : ¬IsSquare d := fun hs => hnot (mem_filter.mpr ⟨hd, hs⟩)
    rw [squareLift_eq_zero hs, zero_mul]
  rw [← hfilter]
  symm
  apply sum_bij (fun b _ => b ^ 2)
  · intro b hb
    obtain ⟨hb1, hbN⟩ := mem_Icc.mp hb
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, Nat.le_sqrt'.mp hbN⟩,
      (isSquare_iff_exists_sq _).mpr ⟨b, rfl⟩⟩
  · intro a _ b _ heq
    nlinarith
  · intro d hd
    obtain ⟨hdN, hs⟩ := mem_filter.mp hd
    obtain ⟨b, rfl⟩ := hs.exists_sq
    exact ⟨b, mem_Icc.mpr ⟨by nlinarith [(mem_Icc.mp hdN).1],
      Nat.le_sqrt'.mpr (mem_Icc.mp hdN).2⟩, rfl⟩
  · intro b _
    rw [squareLift_sq]

private theorem Ico_add_one (a b : ℕ) : Ico a (b + 1) = Icc a b := by
  ext d
  simp only [mem_Ico, mem_Icc]
  omega

/-- The pointwise Möbius identity underlying squarefree inclusion-exclusion. -/
theorem moebius_sq_sum_square_divisors (n : ℕ) :
    (moebius n : ℝ) ^ 2 =
      ∑ b ∈ Icc 1 n.sqrt, if b ^ 2 ∣ n then (moebius b : ℝ) else 0 := by
  classical
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) squareLift_moebius_convolution
  simp only [coe_mul_zeta_apply, pmul_apply, intCoe_apply] at h
  rw [← pow_two] at h
  rw [← h, Nat.divisors, sum_filter, Ico_add_one]
  calc
    _ = ∑ d ∈ Icc 1 n, squareLift (moebius : ArithmeticFunction ℝ) d *
        (if d ∣ n then 1 else 0) := by
      apply sum_congr rfl
      intro d _
      split_ifs <;> simp
    _ = _ := by
      rw [sum_squareLift]
      apply sum_congr rfl
      intro b _
      split_ifs <;> simp

theorem wheelKernel_apply_pos (M : ℕ) {n : ℕ} (hn : n ≠ 0) :
    wheelKernel M n = if n.Coprime M then 1 else 0 := by
  rw [wheelKernel, coprimeRestriction_apply]
  simp only [natCoe_apply, zeta_apply, if_neg hn, Nat.cast_one]

theorem sum_wheelKernel (M N : ℕ) :
    (∑ n ∈ Icc 1 N, wheelKernel M n) = (prefixCount M N : ℝ) := by
  rw [← Ico_add_one, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, prefixCount, Int.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [wheelKernel_apply_pos M (by omega)]
  simp only [unitIndicator, Nat.add_comm 1, Int.cast_ite, Int.cast_one, Int.cast_zero]

/-- Exact natural-cutoff count, prior to the real square-root presentation. -/
theorem squarefreeCount_nat_inclusion_exclusion (M N : ℕ) :
    (sieveSupport M N).card = ∑ b ∈ (Icc 1 N.sqrt).filter (fun b => b.Coprime M),
      (moebius b : ℝ) * (prefixCount M (N / b ^ 2) : ℝ) := by
  classical
  rw [← sum_squarefreeKernel, ← squarefreeKernel_moebius_convolution,
    sum_dirichlet_convolution]
  simp only [sum_wheelKernel]
  rw [sum_squareLift, sum_filter]
  apply sum_congr rfl
  intro b _
  rw [wheelMoebius, coprimeRestriction_apply]
  split_ifs <;> simp

theorem nat_sqrt_floor_eq_floor_sqrt {X : ℝ} (hX : 0 ≤ X) :
    Nat.sqrt ⌊X⌋₊ = ⌊Real.sqrt X⌋₊ := by
  apply Nat.le_antisymm
  · rw [Nat.le_floor_iff (Real.sqrt_nonneg X), Real.le_sqrt (by positivity) hX]
    have h := (Nat.le_floor_iff hX).mp (Nat.sqrt_le' ⌊X⌋₊)
    simpa only [Nat.cast_pow] using h
  · rw [Nat.le_sqrt', Nat.le_floor_iff hX, Nat.cast_pow]
    apply (Real.le_sqrt (by positivity) hX).mp
    exact Nat.floor_le (Real.sqrt_nonneg X)

/-- The manuscript's squarefree inclusion-exclusion formula, for every real X≥0. -/
theorem squarefreeCount_inclusion_exclusion (M : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    squarefreeCount M X =
      ∑ b ∈ (Icc 1 ⌊Real.sqrt X⌋₊).filter (fun b => b.Coprime M),
        (moebius b : ℝ) * realCount M (X / (b : ℝ) ^ 2) := by
  rw [squarefreeCount, squarefreeCount_nat_inclusion_exclusion,
    nat_sqrt_floor_eq_floor_sqrt hX]
  apply sum_congr rfl
  intro b _
  rw [realCount, ← Nat.cast_pow, Nat.floor_div_natCast]

end BrunTitchmarsh

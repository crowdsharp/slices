import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import BrunTitchmarsh.SquarefreeConvolution

/-! Finite summatory Dirichlet convolution and the exact real-cutoff identity.
The divisor-pair reindexing is proved here; no convergence claim is used.
-/
namespace BrunTitchmarsh
open Finset ArithmeticFunction

theorem sum_dirichlet_convolution (f g : ArithmeticFunction ℝ) (W : ℕ) :
    (∑ n ∈ Icc 1 W, (f * g) n) =
      ∑ d ∈ Icc 1 W, f d * ∑ m ∈ Icc 1 (W / d), g m := by
  simp only [ArithmeticFunction.mul_apply, mul_sum]
  rw [sum_sigma', sum_sigma']
  apply sum_bij (fun a _ => ⟨a.2.1, a.2.2⟩)
  · rintro ⟨n, d, m⟩ ha
    rcases mem_sigma.mp ha with ⟨hn, hdm⟩
    rcases mem_Icc.mp hn with ⟨hn1, hnW⟩
    rcases Nat.mem_divisorsAntidiagonal.mp hdm with ⟨hprod, hn0⟩
    have hd : 0 < d := by nlinarith
    have hm : 0 < m := by nlinarith
    simp only [mem_sigma, mem_Icc]
    exact ⟨⟨hd, by nlinarith⟩, hm, (Nat.le_div_iff_mul_le hd).mpr (by nlinarith)⟩
  · rintro ⟨n, d, m⟩ ha ⟨n', d', m'⟩ hb heq
    have hdm := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp ha).2).1
    have hdm' := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hb).2).1
    have hd : d = d' := congrArg Sigma.fst heq
    have hm : m = m' := by simpa using congrArg (fun a : Σ _ : ℕ, ℕ => a.2) heq
    dsimp at hdm hdm'
    subst d'; subst m'; subst n; subst n'
    rfl
  · rintro ⟨d, m⟩ hb
    rcases mem_sigma.mp hb with ⟨hd, hm⟩
    rcases mem_Icc.mp hd with ⟨hd1, hdW⟩
    rcases mem_Icc.mp hm with ⟨hm1, hmW⟩
    refine ⟨⟨d * m, d, m⟩, ?_, rfl⟩
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨by nlinarith, by simpa [Nat.mul_comm] using
      (Nat.le_div_iff_mul_le hd1).mp hmW⟩, trivial, by positivity⟩
  · intro a _
    rfl

theorem sum_positive_eq_sum_range (f : ArithmeticFunction ℝ) (W : ℕ) :
    (∑ n ∈ Icc 1 W, f n) = ∑ n ∈ range (W + 1), f n := by
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (by omega)]
  simp

theorem sum_squarefreeKernel (M W : ℕ) :
    (∑ n ∈ Icc 1 W, squarefreeKernel M n) = (sieveSupport M W).card := by
  classical
  rw [sum_positive_eq_sum_range, card_eq_sum_ones, Nat.cast_sum]
  simp only [sieveSupport, sum_filter, Nat.cast_one, squarefreeKernel_apply]

theorem sum_upsilonKernel (M W : ℕ) :
    (∑ n ∈ Icc 1 W, upsilonKernel M n) = sieveUpsilon (sieveSupport M W) := by
  classical
  rw [sum_positive_eq_sum_range]
  simp only [sieveUpsilon, sieveSupport, sum_filter, upsilonKernel_apply]

/-- The natural-cutoff version, already attached to the existing sieve sum. -/
theorem sieveUpsilon_convolution (M W : ℕ) :
    sieveUpsilon (sieveSupport M W) =
      ∑ d ∈ Icc 1 W, convolutionWeight M d * (sieveSupport M (W / d)).card := by
  rw [← sum_upsilonKernel, ← squarefree_convolution, mul_comm,
    sum_dirichlet_convolution]
  simp only [sum_squarefreeKernel]

noncomputable def squarefreeCount (M : ℕ) (X : ℝ) : ℝ :=
  (sieveSupport M ⌊X⌋₊).card

noncomputable def upsilonSum (M : ℕ) (W : ℝ) : ℝ :=
  sieveUpsilon (sieveSupport M ⌊W⌋₊)

/-- Manuscript Lemma 4.3(2), with a real cutoff and its explicit coprimality restriction. -/
theorem upsilonSum_convolution (M : ℕ) (W : ℝ) :
    upsilonSum M W = ∑ d ∈ (Icc 1 ⌊W⌋₊).filter (fun d => d.Coprime M),
      convolutionWeight M d * squarefreeCount M (W / d) := by
  classical
  rw [upsilonSum, sieveUpsilon_convolution, sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases hd : d.Coprime M
  · rw [if_pos hd, squarefreeCount, Nat.floor_div_natCast]
  · rw [if_neg hd, convolutionWeight_eq_zero hd, zero_mul]

end BrunTitchmarsh

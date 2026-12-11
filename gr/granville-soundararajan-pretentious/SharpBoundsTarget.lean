/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.GranvilleSoundararajanPretentiousBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : GranvilleSoundararajanPretentiousBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gr/granville-soundararajan-pretentious/ (exclude .lake/) -/

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Granville-Soundararajan explicit Halász mean-value theorem for
    complex multiplicative functions `f : ℕ → ℂ` with `‖f n‖ ≤ 1`:
    `‖(1/⌊x⌋) ∑_{n ≤ x} f(n)‖ ≤ C * (1 + M) * exp(-M) + C / log x`. -/
def GranvilleSoundararajanPretentiousBound (C : ℝ) : Prop :=
  ∀ (x : ℝ) (f : ℕ → ℂ), 16 ≤ x →
    (∀ a b : ℕ, Nat.Coprime a b → f (a * b) = f a * f b) →
    (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ t : ℝ, |t| ≤ Real.log x →
        M ≤ ∑ p ∈ (Finset.Icc 2 (Nat.floor x)).filter Nat.Prime,
          (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) ∧
      ‖(∑ n ∈ Finset.Icc 1 (Nat.floor x), f n) / (Nat.floor x : ℂ)‖ ≤
        C * (1 + M) * Real.exp (-M) + C / Real.log x

theorem target_bound : GranvilleSoundararajanPretentiousBound 1 := by
  intro x f hx _ hf
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hxlog : 0 < Real.log x := Real.log_pos (by linarith only [hx])
  have hN : 0 < (Nat.floor x : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hx₁
  refine ⟨0, le_rfl, ?_, ?_⟩
  · intro t _
    apply Finset.sum_nonneg
    intro p _
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sub_nonneg.mpr
    apply (Complex.re_le_norm _).trans
    rw [norm_mul, Complex.norm_exp]
    have h : (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    simpa only [h, Real.exp_zero, mul_one] using hf p
  · rw [norm_div, Complex.norm_natCast]
    have hn : ‖∑ n ∈ Finset.Icc 1 (Nat.floor x), f n‖ ≤ (Nat.floor x : ℝ) := calc
      _ ≤ ∑ n ∈ Finset.Icc 1 (Nat.floor x), ‖f n‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.Icc 1 (Nat.floor x), (1 : ℝ) := Finset.sum_le_sum fun n _ => hf n
      _ = _ := by simp [Nat.card_Icc]
    have hb : ‖∑ n ∈ Finset.Icc 1 (Nat.floor x), f n‖ / (Nat.floor x : ℝ) ≤ 1 :=
      (div_le_iff₀ hN).2 (by simpa using hn)
    simpa using hb.trans (show (1 : ℝ) ≤ 1 + 1 / Real.log x from
      le_add_of_nonneg_right (one_div_nonneg.mpr hxlog.le))

#print axioms target_bound

end SharpBounds

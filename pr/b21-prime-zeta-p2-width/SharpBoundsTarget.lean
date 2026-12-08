import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Prime zeta value `P(2) = ∑' p, if p.Prime then (p:ℝ)⁻² else 0`
    lies in a certified rational interval `[lo, hi]` (`lo, hi : ℚ`) of width `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B21PrimeZetaP2WidthBound (W : ℝ) : Prop :=
  ∃ (lo hi : ℚ),
    (lo : ℝ) ≤ (∑' p : ℕ, if p.Prime then ((p : ℝ) ^ 2)⁻¹ else 0) ∧
    (∑' p : ℕ, if p.Prime then ((p : ℝ) ^ 2)⁻¹ else 0) ≤ (hi : ℝ) ∧
    (hi : ℝ) - (lo : ℝ) ≤ W

private def primePartial (N : ℕ) : ℚ :=
  ∑ p ∈ Finset.range (N + 1), if p.Prime then ((p : ℚ) ^ 2)⁻¹ else 0

private theorem enclosure (N : ℕ) (hN : 0 < N) :
    let S := ∑' p : ℕ, if p.Prime then ((p : ℝ) ^ 2)⁻¹ else 0
    (primePartial N : ℝ) ≤ S ∧ S ≤ (primePartial N : ℝ) + 1 / (N : ℝ) ^ 1 := by
  let f (p : ℕ) : ℝ := if p.Prime then ((p : ℝ) ^ 2)⁻¹ else 0
  have nonneg (p : ℕ) : 0 ≤ f p := by dsimp [f]; split <;> positivity
  have hs : Summable f := Summable.of_nonneg_of_le nonneg
    (fun p => by dsimp [f]; split <;> first | exact le_rfl | positivity)
    (Real.summable_nat_pow_inv (p := 2) |>.mpr (by decide))
  have hprimePartial : (primePartial N : ℝ) = ∑ p ∈ Finset.range (N + 1), f p := by
    simp [primePartial, f, apply_ite Rat.cast]
  refine ⟨hprimePartial ▸ hs.sum_le_tsum _ (fun n _ => nonneg n), ?_⟩
  change (∑' p, f p) ≤ _
  rw [← hs.sum_add_tsum_nat_add (N + 1), ← hprimePartial]
  apply add_le_add_right
  apply Real.tsum_le_of_sum_range_le (fun n => nonneg _)
  intro m
  have bound (k : ℕ) :
      (∑ i ∈ Finset.range k, f (i + (N + 1))) + 1 / ((k : ℝ) + N) ^ 1 ≤ 1 / (N : ℝ) ^ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have h : (0 : ℝ) < (k : ℝ) + N := by positivity
      have step : f (k + (N + 1)) + 1 / ((k : ℝ) + 1 + N) ^ 1 ≤ 1 / ((k : ℝ) + N) ^ 1 := by
        have diff (a : ℝ) (ha : 0 < a) : ((a+1)^2)⁻¹ + 1/(a+1)^1 ≤ 1/a^1 := by
          have hp : 0 < a + 1 := by positivity
          field_simp
          nlinarith [sq_nonneg a, sq_nonneg (a+1)]
        have hterm : f (k + (N + 1)) ≤ ((((k : ℝ) + N) + 1)^2)⁻¹ := by
          dsimp [f]
          split
          · push_cast
            rw [add_assoc]
          · positivity
        rw [show (k : ℝ) + 1 + N = ((k : ℝ) + N) + 1 by ring]
        linarith only [hterm, diff _ h]
      linarith
  exact le_trans (le_add_of_nonneg_right (by positivity)) (bound m)

theorem target_bound : B21PrimeZetaP2WidthBound (1/10000000000) := by
  let N : ℕ := 10000000000
  have h := enclosure N (by decide)
  refine ⟨primePartial N, primePartial N + 1 / (N : ℚ) ^ 1, h.1, ?_, ?_⟩
  · push_cast
    exact h.2
  · push_cast
    rw [add_sub_cancel_left]
    norm_num [N]

#print axioms target_bound

end SharpBounds

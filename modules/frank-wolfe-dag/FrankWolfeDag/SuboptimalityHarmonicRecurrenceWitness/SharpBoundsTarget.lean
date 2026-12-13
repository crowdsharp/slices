import FrankWolfeDag.Specs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FrankWolfeDag.SuboptimalityHarmonicRecurrenceWitness

/- The scalar induction adapts albenweeks's CrowdSharp lemma #5379. -/
theorem subopt_harmonic_rec_ok : Specs.SuboptimalityHarmonicRecurrenceWitnessSpec := by
  intro C h hC step
  have normalized (t : ℕ) :
      h (t + 1) ≤ (1 - 2 / ((t : ℝ) + 2)) * h t + (2 * C) / ((t : ℝ) + 2) ^ 2 := by
    have hs := step t
    dsimp only at hs
    have hden : 0 < (t : ℝ) + 2 := by positivity
    have hterm : ((2 / ((t : ℝ) + 2)) ^ 2 / 2) * C = (2 * C) / ((t : ℝ) + 2) ^ 2 := by
      field_simp [ne_of_gt hden]
    rwa [hterm] at hs
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have h0 := normalized 0
    norm_num at h0 ⊢
    linarith only [h0, hC]
  | succ k _ ih =>
    let d : ℝ := (k : ℝ) + 2
    have hd : 0 < d := by dsimp [d]; positivity
    have hd1 : 0 < d + 1 := by positivity
    have htwo : (2 : ℝ) ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg k (α := ℝ)]
    have hcoef : 0 ≤ 1 - 2 / d := sub_nonneg.mpr ((div_le_iff₀ hd).2 (by simpa using htwo))
    have hdiff : 2 * C / (d + 1) - ((1 - 2 / d) * (2 * C / d) + 2 * C / d ^ 2) =
        2 * C / (d ^ 2 * (d + 1)) := by
      field_simp [ne_of_gt hd, ne_of_gt hd1]
      ring
    calc
      h (k + 1) ≤ (1 - 2 / d) * h k + 2 * C / d ^ 2 := normalized k
      _ ≤ (1 - 2 / d) * (2 * C / d) + 2 * C / d ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left ih hcoef) le_rfl
      _ ≤ (2 * C) / (d + 1) := by
        apply sub_nonneg.mp
        rw [hdiff]
        exact div_nonneg (by positivity) (mul_nonneg (sq_nonneg d) hd1.le)
      _ = (2 * C) / (((k + 1 : ℕ) : ℝ) + 2) := by
        push_cast
        congr 1
        dsimp [d]
        ring

#print axioms subopt_harmonic_rec_ok
end FrankWolfeDag.SuboptimalityHarmonicRecurrenceWitness

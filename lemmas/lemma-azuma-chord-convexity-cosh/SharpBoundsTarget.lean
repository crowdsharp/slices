/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_azuma_chord_convexity_cosh/ -/

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Azuma Chord-Convexity Zero-Mean MGF Reduction (𝔼[e^{sX}] ≤ cosh(s c) for |X| ≤ c, 𝔼[X] = 0) (`lemma-azuma-chord-convexity-cosh`): Convexity of exp along [−c, c] upper-bounds e^{sx} by the secant line through (−c, e^{−sc}) and (c, e^{sc}), whose linear slope vanishes under 𝔼[X] = 0. -/
def lemma_azuma_chord_convexity_cosh_spec : Prop :=
  ∀ (m : ℕ) (p x : Fin m → ℝ) (c s : ℝ),
    0 < c →
    (∀ i : Fin m, 0 ≤ p i ∧ |x i| ≤ c) →
    (∑ i : Fin m, p i = 1) →
    (∑ i : Fin m, p i * x i = 0) →
    (∑ i : Fin m, p i * Real.exp (s * x i)) ≤ (Real.exp (s * c) + Real.exp (-s * c)) / 2

private theorem chordAverage (m : ℕ) (p x : Fin m → ℝ) (c s : ℝ) (hc : 0 < c)
    (hb : ∀ i, 0 ≤ p i ∧ |x i| ≤ c) (hp : ∑ i, p i = 1) (hz : ∑ i, p i * x i = 0) :
    (∑ i, p i * Real.exp (s * x i)) ≤ Real.cosh (s*c) := by
  have hpoint (i : Fin m) :
      Real.exp (s*x i) ≤ Real.cosh (s*c) + (x i/c)*Real.sinh (s*c) := by
    have ha : |x i/c| ≤ 1 := by
      rw [abs_div, abs_of_pos hc]
      exact (div_le_iff₀ hc).2 (by simpa only [one_mul] using (hb i).2)
    have he : (x i/c)*(s*c) = s*x i := by field_simp [hc.ne']
    simpa only [he] using Real.exp_mul_le_cosh_add_mul_sinh ha (s*c)
  have hzero : (∑ i, p i * (x i/c)) = 0 := by
    simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, hz, zero_mul]
  calc
    _ ≤ ∑ i, p i * (Real.cosh (s*c) + (x i/c)*Real.sinh (s*c)) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hb i).1)
    _ = _ := by
      simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
        hp, hzero, one_mul, zero_mul, add_zero]

theorem target_lemma : lemma_azuma_chord_convexity_cosh_spec := by
  intro m p x c s hc hb hp hz
  simpa only [Real.cosh_eq, neg_mul] using chordAverage m p x c s hc hb hp hz

#print axioms target_lemma

end CrowdSharp.Lemmas

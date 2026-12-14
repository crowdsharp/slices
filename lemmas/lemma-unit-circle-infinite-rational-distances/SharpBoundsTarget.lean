/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_unit_circle_infinite_rational_distances/ -/

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Lemmas
open scoped Classical

noncomputable section

namespace CrowdSharp.Lemmas

/-- Dense Rational-Distance Points on the Unit Circle (Parametrizing u(t) = ((1−t²)/(1+t²), 2t/(1+t²)) at t = 2m/(1−m²) Gives Rational Chord Lengths |u(t₁) − u(t₂)| ∈ ℚ!) (`lemma-unit-circle-infinite-rational-distances`): Explains why Erdős–Ulam CANNOT be proved by 1D curve restrictions alone: setting cos α = (1−t²)/(1+t²), sin α = 2t/(1+t²) (t ∈ ℚ) and doubling the angle to P(t) = (cos 2α, sin 2α) places a dense set of points on the unit circle S¹ whose pairwise chord distances 2|sin(α₁ − α₂)| = 2|sin α₁ cos α₂ − cos α₁ sin α₂| are ALL RATIONAL! -/
def CircleDoubleRational (t : ℚ) : Fin 2 → ℝ :=
  let c : ℝ := (1 - ((t : ℝ) ^ 2)) / (1 + ((t : ℝ) ^ 2))
  let s : ℝ := (2 * (t : ℝ)) / (1 + ((t : ℝ) ^ 2))
  ![c ^ 2 - s ^ 2, 2 * s * c]

def lemma_unit_circle_infinite_rational_distances_spec : Prop :=
  ∀ t₁ t₂ : ℚ,
    (((CircleDoubleRational t₁ 0) ^ 2) + ((CircleDoubleRational t₁ 1) ^ 2) = 1) ∧
    ∃ r : ℚ,
      ((CircleDoubleRational t₁ 0 - CircleDoubleRational t₂ 0) ^ 2) +
      ((CircleDoubleRational t₁ 1 - CircleDoubleRational t₂ 1) ^ 2) = ((r : ℝ) ^ 2)


private def cosHalf (t : ℚ) : ℚ := (1 - t^2) / (1 + t^2)
private def sinHalf (t : ℚ) : ℚ := 2*t / (1 + t^2)

private theorem normHalf (t : ℚ) : cosHalf t ^ 2 + sinHalf t ^ 2 = 1 := by
  unfold cosHalf sinHalf
  have h : (1 + t^2 : ℚ) ≠ 0 := by positivity
  field_simp
  ring

private theorem coords (t : ℚ) :
    CircleDoubleRational t 0 = ((cosHalf t : ℝ)^2 - (sinHalf t : ℝ)^2) ∧
    CircleDoubleRational t 1 = 2*(sinHalf t : ℝ)*(cosHalf t : ℝ) := by
  simp only [CircleDoubleRational, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    cosHalf, sinHalf, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one,
    Rat.cast_pow, Rat.cast_mul, Rat.cast_ofNat, and_self]

theorem target_lemma : lemma_unit_circle_infinite_rational_distances_spec := by
  intro t u
  have ht : ((cosHalf t : ℝ)^2 + (sinHalf t : ℝ)^2) = 1 := by exact_mod_cast normHalf t
  have hu : ((cosHalf u : ℝ)^2 + (sinHalf u : ℝ)^2) = 1 := by exact_mod_cast normHalf u
  rcases coords t with ⟨ct,st⟩
  rcases coords u with ⟨cu,su⟩
  constructor
  · rw [ct,st]
    calc
      _ = ((cosHalf t : ℝ)^2 + (sinHalf t : ℝ)^2)^2 := by ring
      _ = 1 := by rw [ht, one_pow]
  · refine ⟨2*(cosHalf t * sinHalf u - sinHalf t * cosHalf u), ?_⟩
    rw [ct,st,cu,su]
    push_cast
    linear_combination ((cosHalf t : ℝ)^2 + (sinHalf t : ℝ)^2 -
      (cosHalf u : ℝ)^2 - (sinHalf u : ℝ)^2) * (ht-hu)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

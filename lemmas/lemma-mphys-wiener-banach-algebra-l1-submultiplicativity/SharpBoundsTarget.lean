/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-mphys-wiener-banach-algebra-l1-submultiplicativity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-mphys-wiener-banach-algebra-l1-submultiplicativity/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-!
# ℓ¹(G) Convolution Banach-Algebra Norm Submultiplicativity Core ((|a₁| + |a₂|)(|b₁| + |b₂|) ≥ |a₁b₁ + a₂b₂| + |a₁b₂ + a₂b₁|)
CrowdSharp Stage 0 structural lemma `lemma-mphys-wiener-banach-algebra-l1-submultiplicativity` feeding `summit-bost-assembly-conjecture`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-mphys-wiener-banach-algebra-l1-submultiplicativity`. -/
def lemma_statement : Prop :=
  ∀ a1 a2 b1 b2 : ℝ, |a1 * b1 + a2 * b2| + |a1 * b2 + a2 * b1| ≤ (|a1| + |a2|) * (|b1| + |b2|)

theorem target_lemma : lemma_statement := by
  intro a b c d
  calc
    |a * c + b * d| + |a * d + b * c| ≤ (|a*c| + |b*d|) + (|a*d| + |b*c|) :=
      add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ = (|a| + |b|) * (|c| + |d|) := by simp only [abs_mul]; ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma

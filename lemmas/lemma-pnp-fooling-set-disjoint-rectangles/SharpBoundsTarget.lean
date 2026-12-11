import Mathlib.Data.Set.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.pnp_fooling_set_disjoint_rectangles : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : pnp_fooling_set_disjoint_rectangles := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pnp-fooling-set-disjoint-rectangles`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pnp-fooling-set-disjoint-rectangles/ (exclude .lake/) -/



/-!
# Fooling-Set Monochromatic Rectangle Separation Lemma
CrowdSharp Structural Lemma `lemma-pnp-fooling-set-disjoint-rectangles` (P vs. NP Buildup — `summit-communication-sensitivity-lp-xc`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-fooling-set-disjoint-rectangles`. -/
def pnp_fooling_set_disjoint_rectangles : Prop :=
  ∀ {X Y : Type} (f : X → Y → Bool) (A : Set X) (B : Set Y) (b : Bool)
    (x₁ x₂ : X) (y₁ y₂ : Y),
    (∀ x ∈ A, ∀ y ∈ B, f x y = b) →
    (f x₁ y₂ ≠ b ∨ f x₂ y₁ ≠ b) →
    ¬ (x₁ ∈ A ∧ y₁ ∈ B ∧ x₂ ∈ A ∧ y₂ ∈ B)

theorem target_lemma : pnp_fooling_set_disjoint_rectangles := by
  intro X Y f A B b x₁ x₂ y₁ y₂ h hcross hd
  rcases hd with ⟨h1, h2, h3, h4⟩
  rcases hcross with hc | hc
  · exact hc (h x₁ h1 y₂ h4)
  · exact hc (h x₂ h3 y₁ h2)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

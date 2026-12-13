/- CrowdSharp V8.90.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-ruzsa-triangle-to-doubling-diffset-square (ruzsa-difference-triangle-factor -> sumset-doubling-to-diffset-square-factor)
   Formula:  C_diff = u  (1 -> 1)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

namespace CrowdSharpRuzsa

theorem reflected_difference (A : Finset ℤ) :
    (A.image (fun a => -a)).biUnion (fun b => (A.image (fun a => -a)).image (fun c => b-c)) =
      A.biUnion (fun a => A.image (fun b => a-b)) := by
  classical
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨b, hb, a, ha, by simp only [sub_eq_add_neg, neg_neg, add_comm]⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨-b, ⟨b, hb, rfl⟩, -a, ⟨a, ha, rfl⟩, by simp only [sub_eq_add_neg, neg_neg, add_comm]⟩

theorem difference_neg_is_sum (A : Finset ℤ) :
    A.biUnion (fun a => (A.image (fun b => -b)).image (fun b => a-b)) =
      A.biUnion (fun a => A.image (fun b => a+b)) := by
  simp only [Finset.image_image, Function.comp_def, sub_neg_eq_add]

end CrowdSharpRuzsa

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate specializing Ruzsa's difference triangle inequality at B = C = -A. -/
def target_bound : Prop :=
  ∀ (u : ℝ),
    (∀ A B C : Finset ℤ,
      ((A.card * (B.biUnion (fun b => C.image (fun c => b - c))).card : ℕ) : ℝ) ≤
        u * (((A.biUnion (fun a => B.image (fun b => a - b))).card *
              (A.biUnion (fun a => C.image (fun c => a - c))).card : ℕ) : ℝ)) →
    ∀ A : Finset ℤ,
      ((A.card * (A.biUnion (fun a1 => A.image (fun a2 => a1 - a2))).card : ℕ) : ℝ) ≤
        u * (((A.biUnion (fun a1 => A.image (fun a2 => a1 + a2))).card ^ 2 : ℕ) : ℝ)

theorem target_bridge : target_bound := by
  intro u h A
  simpa [CrowdSharpRuzsa.reflected_difference, CrowdSharpRuzsa.difference_neg_is_sum, pow_two]
    using h A (A.image (fun a => -a)) (A.image (fun a => -a))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge

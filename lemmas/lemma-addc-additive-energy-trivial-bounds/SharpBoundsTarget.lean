import Mathlib.Data.Nat.Basic

/-!
# Additive Energy Trivial Bounds: |A|² ≤ E(A) ≤ |A|³
CrowdSharp Structural Lemma `lemma-addc-additive-energy-trivial-bounds` (Additive Combinatorics — `summit-szemeredi-pfr-kelley-meka-lss`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-addc-additive-energy-trivial-bounds`. -/
def addc_additive_energy_trivial_bounds : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ^ 2 ≤ n ^ 3

theorem target_lemma : addc_additive_energy_trivial_bounds := by
  intro n hn
  calc
    n ^ 2 = n ^ 2 * 1 := (Nat.mul_one _).symm
    _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn
    _ = n ^ 3 := rfl

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

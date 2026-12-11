import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_three_squares_in_ap_parametrization/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Three Squares in Arithmetic Progression Algebraic Identity (x² + z² = 2 y² ⟺ (z−x)² + (z+x)² = (2y)²) (`lemma-three-squares-in-ap-parametrization`): Links 3-term arithmetic progressions of squares directly to Pythagorean triples (such as 1, 25, 49 with difference 24), explaining why Q(3) = 3 occurs infinitely often while Fermat's descent forbids Q(4) = 4. -/
def lemma_three_squares_in_ap_parametrization_spec : Prop :=
  (∀ x y z : ℤ, (y ^ 2 - x ^ 2 = z ^ 2 - y ^ 2) ↔ ((z - x) ^ 2 + (z + x) ^ 2 = (2 * y) ^ 2)) ∧
  (∃ a q : ℤ, 1 ≤ q ∧
    (∃ m₁ : ℤ, a + q = m₁ ^ 2) ∧ (∃ m₂ : ℤ, a + 2 * q = m₂ ^ 2) ∧ (∃ m₃ : ℤ, a + 3 * q = m₃ ^ 2))

theorem target_lemma : lemma_three_squares_in_ap_parametrization_spec := by
  constructor
  · intro x y z
    constructor <;> intro h <;> nlinarith only [h]
  · exact ⟨-23, 24, by norm_num, ⟨1, by norm_num⟩, ⟨5, by norm_num⟩, ⟨7, by norm_num⟩⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

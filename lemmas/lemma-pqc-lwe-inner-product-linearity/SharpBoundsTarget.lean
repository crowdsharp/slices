import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pqc-lwe-inner-product-linearity/ -/




/-!
# LWE Linear Secret Recovery Noise-Free Identity: ⟨a₁ + a₂, s⟩ = ⟨a₁, s⟩ + ⟨a₂, s⟩
CrowdSharp Structural Lemma `lemma-pqc-lwe-inner-product-linearity` (`summit-post-quantum-lwe-sis-lattices`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pqc-lwe-inner-product-linearity`. -/
def pqc_lwe_inner_product_linearity : Prop :=
  ∀ (q n : ℕ) (a₁ a₂ s : Fin n → ZMod q),
    (∑ j, (a₁ j + a₂ j) * s j) = (∑ j, a₁ j * s j) + (∑ j, a₂ j * s j)

theorem target_lemma : pqc_lwe_inner_product_linearity := by
  intro q n a₁ a₂ s
  simp only [add_mul, Finset.sum_add_distrib]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

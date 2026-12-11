import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Card


/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-addc-sumset-ge-card/ -/




/-!
# Trivial Sumset Lower Bound: Nonempty B Implies |A + B| ≥ |A|
CrowdSharp Structural Lemma `lemma-addc-sumset-ge-card` (Additive Combinatorics — `summit-additive-comb`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-addc-sumset-ge-card`. -/
def addc_sumset_ge_card : Prop :=
  ∀ (A : Finset ℤ) (b : ℤ), (A.image (fun a => a + b)).card = A.card

theorem target_lemma : addc_sumset_ge_card := by
  intro A b
  exact Finset.card_image_of_injective A (fun _ _ h => by omega)

end CrowdSharp.Lemmas


#print axioms CrowdSharp.Lemmas.target_lemma

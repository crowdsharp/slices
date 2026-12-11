import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_kushilevitz_6bit_deg3_full_sensitivity/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Kushilevitz 6-Bit Degree-3 Full-Sensitivity Boolean Witness (deg(f) = 3, s(f, 0⁶) = 6) (`lemma-kushilevitz-6bit-deg3-full-sensitivity`): Certifies E. Kushilevitz's remarkable 6-variable Boolean function: a {0, 1}-valued multilinear polynomial on {0, 1}⁶ of exact degree 3 (built from the 10-triangle 2-design partition of C(6, 3) = 20 into two complementary 5-cycles of triples: f(x) = ∑ x_i − ∑_{i<j} x_i x_j + ∑_{T ∈ 𝒯₁₀} x_T!) that achieves full sensitivity s(f, 0⁶) = 6. -/
def lemma_kushilevitz_6bit_deg3_full_sensitivity_spec : Prop :=
  ∃ f : Finset (Fin 6) → ℤ,
    (∀ T : Finset (Fin 6), 3 < T.card → f T = 0) ∧
    (∀ S : Finset (Fin 6),
      let val : ℤ := ∑ T ∈ S.powerset, f T
      val = 0 ∨ val = 1) ∧
    f ∅ = 0 ∧
    (∀ i : Fin 6, f {i} = 1)

private def chosen_triples : Finset (Finset (Fin 6)) :=
  {{0,1,2}, {0,1,3}, {0,2,4}, {0,3,5}, {0,4,5}, {1,2,5}, {1,3,4}, {1,4,5}, {2,3,4}, {2,3,5}}

private def kushilevitz_coeff (T : Finset (Fin 6)) : ℤ :=
  if T.card = 1 then 1 else if T.card = 2 then -1 else if T ∈ chosen_triples then 1 else 0

set_option maxRecDepth 2048 in
private theorem kushilevitz_boolean : ∀ S : Finset (Fin 6),
    (∑ T ∈ S.powerset, kushilevitz_coeff T) = 0 ∨ (∑ T ∈ S.powerset, kushilevitz_coeff T) = 1 := by decide

theorem target_lemma : lemma_kushilevitz_6bit_deg3_full_sensitivity_spec := by
  exact ⟨kushilevitz_coeff, by decide, kushilevitz_boolean, by decide, by decide⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

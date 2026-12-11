import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_c3_triangle_requires_three_edge_weights/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Triangle K₃ Lower Bound: Weights {1, 2} Cannot Neighbor-Sum Distinguish K₃ (`lemma-c3-triangle-requires-three-edge-weights`): On K₃, two vertices share their connecting edge weight and differ by the opposite two edge weights, so {1, 2}-weights force a collision by pigeonhole whereas weights (1, 2, 3) yield distinct sums (3, 4, 5). -/
def lemma_c3_triangle_requires_three_edge_weights_spec : Prop :=
  (∀ (w01 w02 w12 : ℕ),
    1 ≤ w01 → w01 ≤ 2 → 1 ≤ w02 → w02 ≤ 2 → 1 ≤ w12 → w12 ≤ 2 →
    (w01 + w02 = w01 + w12) ∨ (w01 + w02 = w02 + w12) ∨ (w01 + w12 = w02 + w12)) ∧
  (∃ (w01 w02 w12 : ℕ),
    1 ≤ w01 ∧ w01 ≤ 3 ∧ 1 ≤ w02 ∧ w02 ≤ 3 ∧ 1 ≤ w12 ∧ w12 ≤ 3 ∧
    (w01 + w02 ≠ w01 + w12) ∧ (w01 + w02 ≠ w02 + w12) ∧ (w01 + w12 ≠ w02 + w12))

theorem target_lemma : lemma_c3_triangle_requires_three_edge_weights_spec := by
  constructor
  · intro a b c ha ha₂ hb hb₂ hc hc₂
    omega
  · exact ⟨1, 2, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

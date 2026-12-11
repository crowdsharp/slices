import Mathlib.Combinatorics.SimpleGraph.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_tensor_product_projection_coloring_upper/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Tensor-Product Projection Coloring Upper Bound (k-Colorable G or H ⟹ k-Colorable G × H) (`lemma-tensor-product-projection-coloring-upper`): Proves that projecting onto either factor immediately lifts any proper k-coloring of G or of H to a proper k-coloring of the categorical tensor product G × H. -/
def lemma_tensor_product_projection_coloring_upper_spec : Prop :=
  ∀ (n m k : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
    ((∃ cG : Fin n → Fin k, ∀ u v, G.Adj u v → cG u ≠ cG v) ∨
     (∃ cH : Fin m → Fin k, ∀ u v, H.Adj u v → cH u ≠ cH v)) →
    ∃ cP : Fin n × Fin m → Fin k,
      ∀ p q : Fin n × Fin m, G.Adj p.1 q.1 ∧ H.Adj p.2 q.2 → cP p ≠ cP q

theorem target_lemma : lemma_tensor_product_projection_coloring_upper_spec := by
  intro n m k G H h
  rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact ⟨fun p => c p.1, fun p q h => hc p.1 q.1 h.1⟩
  · exact ⟨fun p => c p.2, fun p q h => hc p.2 q.2 h.2⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

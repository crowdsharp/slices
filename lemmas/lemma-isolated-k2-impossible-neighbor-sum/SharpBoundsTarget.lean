import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_isolated_k2_impossible_neighbor_sum/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Isolated K₂ Obstruction to Any Edge-Weight Neighbor-Sum Coloring (`lemma-isolated-k2-impossible-neighbor-sum`): In any graph containing an isolated edge uv (where u and v have no other neighbors), every symmetric edge weighting assigns identical incident sums w(u,v) to both u and v. -/
def lemma_isolated_k2_impossible_neighbor_sum_spec : Prop :=
  ∀ (n : ℕ) (w : Fin n → Fin n → ℕ) (u v : Fin n),
    u ≠ v →
    (∀ a b : Fin n, w a b = w b a) →
    w u u = 0 → w v v = 0 →
    (∀ z : Fin n, z ≠ v → w u z = 0) →
    (∀ z : Fin n, z ≠ u → w v z = 0) →
    (∑ z : Fin n, w u z) = (∑ z : Fin n, w v z)

theorem target_lemma : lemma_isolated_k2_impossible_neighbor_sum_spec := by
  intro n w u v _ hsym _ _ hu hv
  calc
    _ = w u v := Finset.sum_eq_single v (fun z _ hz => hu z hz) (fun hn => (hn (Finset.mem_univ _)).elim)
    _ = w v u := hsym u v
    _ = _ := (Finset.sum_eq_single u (fun z _ hz => hv z hz) (fun hn => (hn (Finset.mem_univ _)).elim)).symm

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

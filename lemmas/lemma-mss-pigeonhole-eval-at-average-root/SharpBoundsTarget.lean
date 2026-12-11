import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- MSS Average-Root Sign Pigeonhole Lemma (∑ p_i(R) = 0 ⇒ min p_i(R) ≤ 0 ≤ max p_i(R)) (`lemma-mss-pigeonhole-eval-at-average-root`): At the largest root R of the average polynomial P = ∑_{i=1}^m p_i, vanishing of ∑ p_i(R) = 0 forces at least one branch p_j(R) ≥ 0 and one branch p_i(R) ≤ 0. -/
def lemma_mss_pigeonhole_eval_at_average_root_spec : Prop :=
  ∀ (m : ℕ) (v : Fin m → ℝ),
    1 ≤ m → (∑ i : Fin m, v i = 0) →
    (∃ i : Fin m, v i ≤ 0) ∧ (∃ j : Fin m, 0 ≤ v j)

theorem target_lemma : lemma_mss_pigeonhole_eval_at_average_root_spec := by
  intro m v hm hs
  let z : Fin m := ⟨0,by omega⟩
  constructor
  · by_contra! h
    exact (Finset.sum_pos' (fun i _ => (h i).le) ⟨z,Finset.mem_univ _,h z⟩).ne' hs
  · by_contra! h
    exact (Finset.sum_neg' (fun i _ => (h i).le) ⟨z,Finset.mem_univ _,h z⟩).ne hs

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

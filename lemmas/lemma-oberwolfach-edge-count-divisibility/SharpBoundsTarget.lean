import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Open Frontier Foundation Lemma — Exact Edge-Count Identity for 2-Factorizations of K_{2k+1}: |E(K_{2k+1})| = k · (2k + 1) (`lemma-oberwolfach-edge-count-divisibility`):
    Certifies the necessary edge-count divisibility splitting K_{2k+1} into k edge-disjoint 2-factors of size 2k + 1. -/
def lemma_oberwolfach_edge_count_divisibility_spec : Prop :=
  ∀ k : ℕ, (2 * k + 1) * (2 * k) / 2 = k * (2 * k + 1)

theorem target_lemma : lemma_oberwolfach_edge_count_divisibility_spec := by
  intro k
  rw [show (2*k+1)*(2*k) = 2*(k*(2*k+1)) by ring]
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

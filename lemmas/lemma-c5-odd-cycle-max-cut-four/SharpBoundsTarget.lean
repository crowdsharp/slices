import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Odd 5-Cycle C₅ Exact Maximum Bipartite Cut Lemma (max_{S ⊆ Fin 5} |δ(S)| = 4) (`lemma-c5-odd-cycle-max-cut-four`): Proves by parity of sign changes around an odd cycle that no 2-partition of C₅ can cut all 5 edges, locking MAX-CUT(C₅) = 4. -/
def lemma_c5_odd_cycle_max_cut_four_spec : Prop :=
  (∀ c : Fin 5 → Bool,
    (Finset.univ.filter (fun i : Fin 5 => c i ≠ c (i + 1))).card ≤ 4) ∧
  (∃ c : Fin 5 → Bool,
    (Finset.univ.filter (fun i : Fin 5 => c i ≠ c (i + 1))).card = 4)

theorem target_lemma : lemma_c5_odd_cycle_max_cut_four_spec := by
  unfold lemma_c5_odd_cycle_max_cut_four_spec
  decide +kernel

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

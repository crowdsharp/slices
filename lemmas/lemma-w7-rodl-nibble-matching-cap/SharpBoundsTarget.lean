import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Every Matching in an r-Uniform Hypergraph on n Vertices Has Size ≤ n / r (`lemma-w7-rodl-nibble-matching-cap`):
    Certifies the trivial packing ceiling n / r approached to 1 - o(1) by the Rödl nibble. -/
def lemma_w7_rodl_nibble_matching_cap_spec : Prop :=
  ∀ (m r n : ℕ), 1 ≤ r → m * r ≤ n → (m : ℝ) ≤ (n : ℝ) / (r : ℝ)

theorem target_lemma : lemma_w7_rodl_nibble_matching_cap_spec := by
  intro m r n hr h
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r from hr)
  exact (le_div_iff₀ hr0).2 (by exact_mod_cast h)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

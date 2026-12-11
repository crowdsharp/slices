import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.Linarith


namespace CrowdSharp.Lemmas

/-- Mantel Bipartite Product Inequality a·b ≤ (a+b)²/4. -/
noncomputable def lemma_graph_mantel_amgm_spec : Prop :=
  ∀ a b : ℕ, 4 * (a * b) ≤ (a + b) ^ 2

theorem target_lemma : lemma_graph_mantel_amgm_spec := by
  intro a b
  have h : (4:ℤ)*((a:ℤ)*(b:ℤ)) ≤ ((a:ℤ)+(b:ℤ))^2 := by
    nlinarith only [sq_nonneg ((a:ℤ)-(b:ℤ))]
  exact_mod_cast h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

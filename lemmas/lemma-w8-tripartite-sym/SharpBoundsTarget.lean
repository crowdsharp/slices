import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Complete Tripartite Edge Symmetry in (a, b, c). -/
noncomputable def lemma_w8_tripartite_sym_spec : Prop :=
  ∀ a b c : ℕ, a * b + b * c + c * a = b * c + c * a + a * b

theorem target_lemma : lemma_w8_tripartite_sym_spec := by
  intro a b c
  ac_rfl

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

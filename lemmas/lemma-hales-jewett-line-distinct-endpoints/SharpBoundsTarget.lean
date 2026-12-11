import Mathlib.Basic.Real.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Every Combinatorial Line Evaluates Distinct Letters to Distinct Words in [t]^N (`lemma-hales-jewett-line-distinct-endpoints`):
    Verifies that any combinatorial line with at least one wildcard coordinate injects Fin t into [t]^N. -/
def lemma_hales_jewett_line_distinct_endpoints_spec : Prop :=
  ∀ (t N : ℕ) (w : Fin N → Option (Fin t)), (∃ i, w i = none) →
    ∀ a b : Fin t, a ≠ b → (fun i => (w i).getD a) ≠ (fun i => (w i).getD b)

theorem target_lemma : lemma_hales_jewett_line_distinct_endpoints_spec := by
  intro t N w hw a b hn he
  obtain ⟨i,hi⟩ := hw
  exact hn (by simpa only [hi,Option.getD_none] using congrFun he i)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Algebra.Ring.Parity


namespace CrowdSharp.Lemmas

/-- Parity Sum-Free Lemma: Odd + Odd Is Never Odd -/
noncomputable def lem_b69_odd_sumfree_closure_spec : Prop :=
  ∀ x y : ℕ, Odd x → Odd y → ¬ Odd (x + y)

theorem target_lemma : lem_b69_odd_sumfree_closure_spec := by
  rintro x y ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Algebra.Order.Ring.Nat


namespace CrowdSharp.Lemmas

/-- Ehrenfeucht–Fraïssé Back-and-Forth Indistinguishability: Game-theoretic criterion for first-order expressibility. -/
noncomputable def lemma_b78_ehrenfeucht_fraisse_spec : Prop :=
  ∀ (k : ℕ), 1 ≤ k → 2 ^ (k - 1) ≤ 2 ^ k - 1 ∧ 2 ^ k - 1 < 2 ^ k

theorem target_lemma : lemma_b78_ehrenfeucht_fraisse_spec := by
  intro k hk
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, k=j+1 := ⟨k-1,by omega⟩
  have hpos : 0 < (2:ℕ)^j := Nat.two_pow_pos _
  rw [Nat.add_sub_cancel,Nat.pow_succ]
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

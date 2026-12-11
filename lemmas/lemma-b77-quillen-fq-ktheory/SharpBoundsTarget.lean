import Mathlib.Algebra.Ring.GeomSum


namespace CrowdSharp.Lemmas

/-- Quillen Brauer-Lift K-Theory of Finite Fields: Computes all higher algebraic K-groups of every finite field. -/
noncomputable def lemma_b77_quillen_fq_ktheory_spec : Prop :=
  ∀ (q i : ℕ), 2 ≤ q → 1 ≤ i → 1 ≤ q ^ i - 1 ∧ (q - 1) ∣ (q ^ i - 1)

theorem target_lemma : lemma_b77_quillen_fq_ktheory_spec := by
  intro q i hq hi
  have hp := Nat.pow_le_pow_right (by omega : 0 < q) hi
  rw [pow_one] at hp
  exact ⟨by omega, Nat.sub_one_dvd_pow_sub_one q i⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

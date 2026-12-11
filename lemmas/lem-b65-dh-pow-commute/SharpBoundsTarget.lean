import Mathlib.Data.ZMod.Basic


namespace CrowdSharp.Lemmas

/-- Group Exponentiation Commutativity: (g^a)^b = (g^b)^a -/
noncomputable def lem_b65_dh_pow_commute_spec : Prop :=
  ∀ (g : ZMod 23) (a b : ℕ), (g ^ a) ^ b = (g ^ b) ^ a

theorem target_lemma : lem_b65_dh_pow_commute_spec := by
  intro g a b
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

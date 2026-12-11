import Mathlib.Data.ZMod.Basic


namespace CrowdSharp.Lemmas

/-- RSA Decryption Theorem mod 33: ∀ m : ZMod 33, m^{21} = m -/
noncomputable def lem_b65_rsa_33_exact_spec : Prop :=
  ∀ m : ZMod 33, m ^ 21 = m

theorem target_lemma : lem_b65_rsa_33_exact_spec := by
  change ∀ m : Fin 33, m ^ 21 = m
  decide +kernel

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

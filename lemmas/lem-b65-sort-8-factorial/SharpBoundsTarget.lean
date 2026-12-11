import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum


namespace CrowdSharp.Lemmas

/-- Decision-Tree Comparison Inequality: 2^{15} < 8! ≤ 2^{16} -/
noncomputable def lem_b65_sort_8_factorial_spec : Prop :=
  Fintype.card (Equiv.Perm (Fin 8)) = Nat.factorial 8 ∧ 2 ^ 15 < Fintype.card (Equiv.Perm (Fin 8)) ∧ (∀ k : ℕ, Fintype.card (Equiv.Perm (Fin 8)) ≤ 2 ^ k → 16 ≤ k)

theorem target_lemma : lem_b65_sort_8_factorial_spec := by
  unfold lem_b65_sort_8_factorial_spec
  rw [Fintype.card_perm, Fintype.card_fin]
  refine ⟨rfl, by norm_num [Nat.factorial], ?_⟩
  intro k hk
  by_contra! h
  have hp : 2 ^ k ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num [Nat.factorial] at hk hp
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

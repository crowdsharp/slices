module

public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace CrowdSharp.Lemmas

/-- Killing–Cartan Dimensions of All Five Exceptional Lie Algebras -/
noncomputable def lem_b70_exceptional_dims_all5_spec : Prop :=
  let rk : Fin 5 → ℕ := ![2, 4, 6, 7, 8]; let rt : Fin 5 → ℕ := ![12, 48, 72, 126, 240]; let dm : Fin 5 → ℕ := ![14, 52, 78, 133, 248]; ∀ i : Fin 5, rk i + rt i = dm i ∧ rk i ∣ rt i

theorem target_lemma : lem_b70_exceptional_dims_all5_spec := by
  unfold lem_b70_exceptional_dims_all5_spec
  decide

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Symmetric Hadamard BIBD Identities for (11, 5, 2) and (15, 7, 3) -/
noncomputable def lem_b73_hadamard_bibd_eq_spec : Prop :=
  ∀ m ∈ ({2, 3} : Finset ℕ), let v := 4 * m + 3; let k := 2 * m + 1; let lam := m; lam * (v - 1) = k * (k - 1)

theorem target_lemma : lem_b73_hadamard_bibd_eq_spec := by
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl <;> decide +kernel

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

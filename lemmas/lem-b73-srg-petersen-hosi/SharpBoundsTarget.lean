import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- SRG Parameter Equations for Petersen (10,3,0,1) and Hoffman–Singleton (50,7,0,1) -/
noncomputable def lem_b73_srg_petersen_hosi_spec : Prop :=
  ∀ d ∈ ({2, 3, 7} : Finset ℕ), let v := d ^ 2 + 1; d * (d - 1) = 1 * (v - d - 1)

theorem target_lemma : lem_b73_srg_petersen_hosi_spec := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl <;> decide +kernel

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

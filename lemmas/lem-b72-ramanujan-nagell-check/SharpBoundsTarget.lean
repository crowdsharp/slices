import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Ramanujan–Nagell & Catalan–Mihăilescu Arithmetic Witnesses -/
noncomputable def lem_b72_ramanujan_nagell_check_spec : Prop :=
  ∀ x ∈ ({1, 3, 5, 11, 181} : Finset ℕ), ∃ n : ℕ, x ^ 2 + 7 = 2 ^ n

theorem target_lemma : lem_b72_ramanujan_nagell_check_spec := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨15, by norm_num⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

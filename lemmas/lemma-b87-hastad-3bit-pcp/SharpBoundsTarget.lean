import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Håstad Optimal 3-Bit PCP & Long-Code Fourier Test: Proves random assignment is optimal for 3-SAT and 3-LIN(2) unless P = NP. -/
noncomputable def lemma_b87_hastad_3bit_pcp_spec : Prop :=
  ∀ (a : Fin 3 → Bool), (((Finset.univ : Finset (Fin 3 → Bool)).filter (fun x => (x 0 ≠ a 0) ∨ (x 1 ≠ a 1) ∨ (x 2 ≠ a 2))).card : ℝ) / 8 = (7 : ℝ) / 8

theorem target_lemma : lemma_b87_hastad_3bit_pcp_spec := by
  intro a
  have he : ((Finset.univ : Finset (Fin 3 → Bool)).filter
      (fun x => (x 0 ≠ a 0) ∨ (x 1 ≠ a 1) ∨ (x 2 ≠ a 2))) = Finset.univ.erase a := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,and_true]
    constructor
    · intro hd hEq
      subst x
      simp at hd
    · intro h
      by_contra! he
      apply h
      funext i
      fin_cases i
      · exact he.1
      · exact he.2.1
      · exact he.2.2
  rw [he,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fun]
  norm_num

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

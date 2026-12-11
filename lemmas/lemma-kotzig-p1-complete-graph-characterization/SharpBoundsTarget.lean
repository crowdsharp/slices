import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Kotzig k = 1 Exact Complete-Graph Characterization (Unique Length-1 Path ⟺ K_n) (`lemma-kotzig-p1-complete-graph-characterization`): Verifies the base case k = 1 of Kotzig's hierarchy: unique length-1 paths characterize complete graphs K_n. -/
def lemma_kotzig_p1_complete_graph_characterization_spec : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    2 ≤ n →
    (∀ u : Fin n, adj u u = false) →
    ((∀ u v : Fin n, u ≠ v → adj u v = true) ↔
     (∀ u v : Fin n, u ≠ v →
      ((Finset.univ.filter (fun p : Fin 2 → Fin n =>
        p 0 = u ∧ p 1 = v ∧ Function.Injective p ∧ adj (p 0) (p 1) = true)).card) = 1))

theorem target_lemma : lemma_kotzig_p1_complete_graph_characterization_spec := by
  classical
  intro n adj hn hl
  constructor
  · intro complete u v huv
    let g (i : Fin 2) := if i = 0 then u else v
    have g0 : g 0 = u := by simp [g]
    have g1 : g 1 = v := by simp [g]
    have gi : Function.Injective g := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [g,Ne.symm huv]
    apply Finset.card_eq_one.mpr
    refine ⟨g,?_⟩
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · rintro ⟨ha,hb,_,_⟩
      funext i
      fin_cases i <;> simp_all
    · rintro rfl
      exact ⟨g0,g1,gi,by simpa [g0,g1] using complete u v huv⟩
  · intro paths u v huv
    have h := paths u v huv
    obtain ⟨f,hf⟩ := Finset.card_pos.mp (h ▸ Nat.zero_lt_one)
    obtain ⟨ha,hb,_,he⟩ := (Finset.mem_filter.mp hf).2
    simpa [ha,hb] using he

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

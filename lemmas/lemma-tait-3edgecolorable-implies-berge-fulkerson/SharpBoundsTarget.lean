import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

open scoped Classical

namespace CrowdSharp.Lemmas

/-- 3-Edge-Colorable Cubic Graphs Satisfy Berge–Fulkerson (Duplicating 3 Color Classes Gives 6-Matching Double Cover) (`lemma-tait-3edgecolorable-implies-berge-fulkerson`): Whenever a cubic graph is 3-edge-colorable, taking each of the 3 color-class perfect matchings twice yields 6 perfect matchings covering every edge with multiplicity 2. -/
def lemma_tait_3edgecolorable_implies_berge_fulkerson_spec : Prop :=
  ∀ (n m : ℕ) (u v : Fin m → Fin n) (col : Fin m → Fin 3),
    (∀ c : Fin 3, ∀ x : Fin n,
      ((Finset.univ.filter (fun e : Fin m => col e = c ∧ (u e = x ∨ v e = x))).card) = 1) →
    ∃ M : Fin 6 → Fin m → Bool,
      (∀ r : Fin 6, ∀ x : Fin n,
        ((Finset.univ.filter (fun e : Fin m => M r e = true ∧ (u e = x ∨ v e = x))).card) = 1) ∧
      (∀ e : Fin m, ((Finset.univ.filter (fun r : Fin 6 => M r e = true)).card) = 2)

theorem target_lemma : lemma_tait_3edgecolorable_implies_berge_fulkerson_spec := by
  intro n m u v col matching
  let c (r : Fin 6) : Fin 3 := ⟨r.val % 3,Nat.mod_lt _ (by decide)⟩
  refine ⟨fun r e => decide (col e = c r),?_,?_⟩
  · intro r x
    simpa using matching (c r) x
  · intro e
    simp only [decide_eq_true_eq]
    generalize col e = k
    fin_cases k <;> decide

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

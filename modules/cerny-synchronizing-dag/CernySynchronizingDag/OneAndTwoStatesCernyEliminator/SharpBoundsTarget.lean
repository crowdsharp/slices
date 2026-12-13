import CernySynchronizingDag.Specs
import Mathlib.Tactic.FinCases

open scoped Classical

namespace CernySynchronizingDag.OneAndTwoStatesCernyEliminator

private theorem fold_injective {S A : Type} (δ : A → S → S)
    (hinj : ∀ a, Function.Injective (δ a)) (w : List A) :
    Function.Injective (fun q => w.foldl (fun s a => δ a s) q) := by
  induction w with
  | nil => exact Function.injective_id
  | cons a w ih => exact ih.comp (hinj a)
theorem one_two_states_cerny_ok : CernySynchronizingDag.Specs.OneAndTwoStatesCernyEliminatorSpec := by
  intro n k δ hn htwo hreset
  rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
  · refine ⟨0, Fin.elim0, 0, by decide, ?_⟩
    intro q
    simpa only [List.ofFn_zero, List.foldl_nil] using (Subsingleton.elim q (0 : Fin 1))
  · obtain ⟨L, w, qstar, h⟩ := hreset
    have hletter : ∃ a : Fin k, δ a 0 = δ a 1 := by
      by_contra! hbad
      have hinj (a : Fin k) : Function.Injective (δ a) := by
        intro x y he
        fin_cases x <;> fin_cases y
        · rfl
        · exact (hbad a he).elim
        · exact (hbad a he.symm).elim
        · rfl
      have hw := fold_injective δ hinj (List.ofFn w)
      exact (by decide : (0 : Fin 2) ≠ 1) (hw ((h 0).trans (h 1).symm))
    obtain ⟨a, ha⟩ := hletter
    refine ⟨1, fun _ => a, δ a 0, by decide, ?_⟩
    intro q
    change (List.ofFn (fun _ : Fin 1 => a)).foldl (fun s a => δ a s) q = δ a 0
    simpa [List.ofFn_succ, List.ofFn_zero] using (show δ a q = δ a 0 by
      fin_cases q
      · rfl
      · exact ha.symm)

end CernySynchronizingDag.OneAndTwoStatesCernyEliminator

import CernySynchronizingDag.Specs
import Mathlib.Tactic.Push

namespace CernySynchronizingDag.PairwiseMergeNecessaryAdapter

open Specs

theorem pairwise_merge_cerny_ok : PairwiseMergeNecessaryAdapterSpec := by
  rintro n k δ hn ⟨L, w, qstar, hreset⟩
  by_contra! h
  have hinj (a : Fin k) : Function.Injective (δ a) := by
    intro u v he
    by_contra huv
    exact h a u v huv he
  have run_injective (as : List (Fin k)) :
      Function.Injective (fun q : Fin n => as.foldl (fun s a => δ a s) q) := by
    induction as with
    | nil => exact Function.injective_id
    | cons a as ih => exact ih.comp (hinj a)
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have he := run_injective (List.ofFn w) ((hreset a).trans (hreset b).symm)
  cases congrArg Fin.val he

#print axioms pairwise_merge_cerny_ok

end CernySynchronizingDag.PairwiseMergeNecessaryAdapter

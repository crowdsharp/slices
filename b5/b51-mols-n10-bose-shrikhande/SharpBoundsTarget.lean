import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mo/b51-mols-n10-bose-shrikhande/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Mutually Orthogonal Latin Squares `N(10) ≥ C`:
    existence of `k` (`C ≤ k`) Latin squares of order `10` that are pairwise orthogonal. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (k : ℕ) (L : Fin k → Fin 10 → Fin 10 → Fin 10),
    C ≤ (k : ℝ) ∧
    (∀ t r, Function.Bijective (fun c : Fin 10 => L t r c)) ∧
    (∀ t c, Function.Bijective (fun r : Fin 10 => L t r c)) ∧
    (∀ t1 t2 : Fin k, t1 ≠ t2 →
      Function.Injective (fun p : Fin 10 × Fin 10 => (L t1 p.1 p.2, L t2 p.1 p.2)))

private theorem injective_of_sorted_finRange {m n : ℕ} {f : Fin m → Fin n}
    (h : List.insertionSort (fun x y => x ≤ y) ((List.finRange m).map f) = List.finRange n) :
    Function.Injective f := by
  have hp := List.perm_insertionSort (fun x y => x ≤ y) ((List.finRange m).map f)
  rw [h] at hp
  have hn := hp.nodup_iff.mp (List.nodup_finRange n)
  exact fun x y hxy => List.inj_on_of_nodup_map hn (List.mem_finRange x) (List.mem_finRange y) hxy

private theorem orthogonal_of_sorted {n : ℕ} {f : Fin n × Fin n → Fin n × Fin n}
    (h : List.insertionSort (fun x y => x ≤ y) ((List.finRange (n*n)).map
      (fun j => finProdFinEquiv (f (finProdFinEquiv.symm j)))) = List.finRange (n*n)) :
    Function.Injective f := by
  intro x y hxy
  have hinj := injective_of_sorted_finRange h
  apply finProdFinEquiv.injective
  apply hinj
  simp only [Equiv.symm_apply_apply, hxy]

private def witness (t : Fin 2) (r c : Fin 10) : Fin 10 :=
  let tables : Array (Array (Array (Fin 10))) := #[
    #[
      #[9, 7, 6, 4, 2, 8, 5, 3, 1, 0],
      #[2, 9, 8, 7, 5, 3, 0, 6, 4, 1],
      #[5, 3, 9, 0, 8, 6, 4, 1, 7, 2],
      #[8, 6, 4, 9, 1, 0, 7, 5, 2, 3],
      #[3, 0, 7, 5, 9, 2, 1, 8, 6, 4],
      #[7, 4, 1, 8, 6, 9, 3, 2, 0, 5],
      #[1, 8, 5, 2, 0, 7, 9, 4, 3, 6],
      #[4, 2, 0, 6, 3, 1, 8, 9, 5, 7],
      #[6, 5, 3, 1, 7, 4, 2, 0, 9, 8],
      #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    ],
    #[
      #[6, 9, 2, 5, 8, 3, 7, 1, 4, 0],
      #[5, 7, 9, 3, 6, 0, 4, 8, 2, 1],
      #[3, 6, 8, 9, 4, 7, 1, 5, 0, 2],
      #[1, 4, 7, 0, 9, 5, 8, 2, 6, 3],
      #[7, 2, 5, 8, 1, 9, 6, 0, 3, 4],
      #[4, 8, 3, 6, 0, 2, 9, 7, 1, 5],
      #[2, 5, 0, 4, 7, 1, 3, 9, 8, 6],
      #[0, 3, 6, 1, 5, 8, 2, 4, 9, 7],
      #[9, 1, 4, 7, 2, 6, 0, 3, 5, 8],
      #[8, 0, 1, 2, 3, 4, 5, 6, 7, 9]
    ]
  ]
  ((tables.getD t.val #[]).getD r.val #[]).getD c.val 0

set_option maxRecDepth 4096 in

theorem target_bound : target_pred (2) := by
  refine ⟨2, witness, le_rfl, ?_, ?_, ?_⟩
  · intro t r
    apply Finite.injective_iff_bijective.mp
    apply injective_of_sorted_finRange
    fin_cases t <;> fin_cases r <;> rfl
  · intro t c
    apply Finite.injective_iff_bijective.mp
    apply injective_of_sorted_finRange
    fin_cases t <;> fin_cases c <;> rfl
  · intro t s h
    apply orthogonal_of_sorted
    fin_cases t <;> fin_cases s <;> first | contradiction | rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mo/b51-mols-n12-johnson-dulmage/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Mutually Orthogonal Latin Squares `N(12) ≥ C`:
    existence of `k` (`C ≤ k`) Latin squares of order `12` that are pairwise orthogonal. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (k : ℕ) (L : Fin k → Fin 12 → Fin 12 → Fin 12),
    C ≤ (k : ℝ) ∧
    (∀ t r, Function.Bijective (fun c : Fin 12 => L t r c)) ∧
    (∀ t c, Function.Bijective (fun r : Fin 12 => L t r c)) ∧
    (∀ t1 t2 : Fin k, t1 ≠ t2 →
      Function.Injective (fun p : Fin 12 × Fin 12 => (L t1 p.1 p.2, L t2 p.1 p.2)))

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

private def witness (t : Fin 5) (r c : Fin 12) : Fin 12 :=
  let tables : Array (Array (Array (Fin 12))) := #[
    #[
      #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
      #[1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10],
      #[2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9],
      #[3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8],
      #[4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3],
      #[5, 4, 7, 6, 9, 8, 11, 10, 1, 0, 3, 2],
      #[6, 7, 4, 5, 10, 11, 8, 9, 2, 3, 0, 1],
      #[7, 6, 5, 4, 11, 10, 9, 8, 3, 2, 1, 0],
      #[8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7],
      #[9, 8, 11, 10, 1, 0, 3, 2, 5, 4, 7, 6],
      #[10, 11, 8, 9, 2, 3, 0, 1, 6, 7, 4, 5],
      #[11, 10, 9, 8, 3, 2, 1, 0, 7, 6, 5, 4]
    ],
    #[
      #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
      #[2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9],
      #[8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7],
      #[5, 4, 7, 6, 9, 8, 11, 10, 1, 0, 3, 2],
      #[1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10],
      #[9, 8, 11, 10, 1, 0, 3, 2, 5, 4, 7, 6],
      #[4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3],
      #[10, 11, 8, 9, 2, 3, 0, 1, 6, 7, 4, 5],
      #[3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8],
      #[6, 7, 4, 5, 10, 11, 8, 9, 2, 3, 0, 1],
      #[11, 10, 9, 8, 3, 2, 1, 0, 7, 6, 5, 4],
      #[7, 6, 5, 4, 11, 10, 9, 8, 3, 2, 1, 0]
    ],
    #[
      #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
      #[3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8],
      #[4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3],
      #[8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7],
      #[7, 6, 5, 4, 11, 10, 9, 8, 3, 2, 1, 0],
      #[10, 11, 8, 9, 2, 3, 0, 1, 6, 7, 4, 5],
      #[11, 10, 9, 8, 3, 2, 1, 0, 7, 6, 5, 4],
      #[2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9],
      #[9, 8, 11, 10, 1, 0, 3, 2, 5, 4, 7, 6],
      #[1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10],
      #[6, 7, 4, 5, 10, 11, 8, 9, 2, 3, 0, 1],
      #[5, 4, 7, 6, 9, 8, 11, 10, 1, 0, 3, 2]
    ],
    #[
      #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
      #[4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3],
      #[3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8],
      #[9, 8, 11, 10, 1, 0, 3, 2, 5, 4, 7, 6],
      #[10, 11, 8, 9, 2, 3, 0, 1, 6, 7, 4, 5],
      #[7, 6, 5, 4, 11, 10, 9, 8, 3, 2, 1, 0],
      #[1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10],
      #[8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7],
      #[11, 10, 9, 8, 3, 2, 1, 0, 7, 6, 5, 4],
      #[5, 4, 7, 6, 9, 8, 11, 10, 1, 0, 3, 2],
      #[2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9],
      #[6, 7, 4, 5, 10, 11, 8, 9, 2, 3, 0, 1]
    ],
    #[
      #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
      #[6, 7, 4, 5, 10, 11, 8, 9, 2, 3, 0, 1],
      #[11, 10, 9, 8, 3, 2, 1, 0, 7, 6, 5, 4],
      #[7, 6, 5, 4, 11, 10, 9, 8, 3, 2, 1, 0],
      #[9, 8, 11, 10, 1, 0, 3, 2, 5, 4, 7, 6],
      #[2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9],
      #[5, 4, 7, 6, 9, 8, 11, 10, 1, 0, 3, 2],
      #[3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8],
      #[10, 11, 8, 9, 2, 3, 0, 1, 6, 7, 4, 5],
      #[8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7],
      #[4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3],
      #[1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10]
    ]
  ]
  ((tables.getD t.val #[]).getD r.val #[]).getD c.val 0

set_option maxRecDepth 4096 in

theorem target_bound : target_pred (5) := by
  refine ⟨5, witness, le_rfl, ?_, ?_, ?_⟩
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

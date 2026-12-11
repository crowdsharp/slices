import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BrualdiHollingsworthM3K6RainbowTreesBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BrualdiHollingsworthM3K6RainbowTreesBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/br/brualdi-hollingsworth-m3-k6-rainbow-trees/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Brualdi–Hollingsworth m = 3 Base Case: Guaranteed Edge-Disjoint Rainbow Spanning Trees in Every 1-Factorization of K₆ (C = 3) (`brualdi-hollingsworth-m3-k6-rainbow-trees`):
    Guaranteed number C of edge-disjoint rainbow spanning trees in every 1-factorization of K_6. -/
def BrualdiHollingsworthM3K6RainbowTreesBound (C : ℝ) : Prop :=
  C ≤ 3 ∧
  ∀ col : Fin 6 → Fin 6 → Fin 5,
    (∀ u v : Fin 6, col u v = col v u) →
    (∀ u : Fin 6, ∀ c : Fin 5, ∃! v : Fin 6, v ≠ u ∧ col u v = c) →
    ∃ (k : ℕ) (sub : Fin k → Finset {q : Fin 6 × Fin 6 // q.1 < q.2}),
      C ≤ (k : ℝ) ∧
      (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → Disjoint (sub r₁) (sub r₂)) ∧
      (∀ r : Fin k, ∀ c : Fin 5, ∃! e ∈ sub r, col e.val.1 e.val.2 = c) ∧
      (∀ r : Fin k, ∀ u v : Fin 6,
        Relation.ReflTransGen (fun a b =>
          ∃ e ∈ sub r, (e.val.1 = a ∧ e.val.2 = b) ∨ (e.val.1 = b ∧ e.val.2 = a)) u v)

private def edgeVertices : Fin 15 → Fin 6 × Fin 6 :=
  ![(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

private def palette : Fin 6 → Fin 15 → Fin 5 :=
  ![![0,1,2,3,4,2,3,4,1,4,0,3,1,0,2],![0,1,2,3,4,2,4,1,3,3,4,0,0,1,2],![0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],![0,1,2,3,4,3,4,2,1,0,4,2,1,3,0],![0,1,2,3,4,4,1,2,3,3,0,2,4,0,1],![0,1,2,3,4,4,3,1,2,0,2,3,4,1,0]]

private def treeSet : Fin 6 → Fin 3 → Finset (Fin 15) :=
  ![![{0,1,2,11,7},{10,8,14,3,9},{13,12,5,6,4}],![{0,1,2,8,10},{11,7,14,3,6},{12,13,5,9,4}],![{0,1,2,13,7},{11,6,10,3,9},{12,14,8,5,4}],![{0,1,2,13,10},{9,8,7,3,6},{14,12,11,5,4}],![{0,1,2,8,12},{10,6,11,3,5},{13,14,7,9,4}],![{0,1,2,11,12},{9,7,8,3,5},{14,13,10,6,4}]]

private def depth : Fin 6 → Fin 3 → Fin 6 → ℕ :=
  ![![![0,1,1,1,2,2],![0,3,2,3,1,2],![0,3,4,2,3,1]],![![0,1,1,1,2,2],![0,2,3,3,1,2],![0,4,3,2,3,1]],![![0,1,1,1,2,2],![0,4,2,3,1,3],![0,2,3,3,2,1]],![![0,1,1,1,2,2],![0,2,4,3,1,3],![0,3,2,3,2,1]],![![0,1,1,1,2,2],![0,3,2,4,1,3],![0,3,3,2,2,1]],![![0,1,1,1,2,2],![0,2,3,4,1,3],![0,3,3,2,2,1]]]

private theorem fiveCases (x : Fin 5) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by
  have h : ∀ x : Fin 5, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by decide
  exact h x

private theorem normalizedCatalog (d : Fin 6 → Fin 6 → Fin 5)
    (sym : ∀ u v, d u v = d v u)
    (proper : ∀ u v w, v ≠ u → w ≠ u → v ≠ w → d u v ≠ d u w)
    (hnormal : ∀ c : Fin 5, d 0 c.succ = c) :
    ∃ s : Fin 6, ∀ i : Fin 15, d (edgeVertices i).1 (edgeVertices i).2 = palette s i := by
  have h0 : d 0 1 = 0 := hnormal 0
  have h1 : d 0 2 = 1 := hnormal 1
  have h2 : d 0 3 = 2 := hnormal 2
  have h3 : d 0 4 = 3 := hnormal 3
  have h4 : d 0 5 = 4 := hnormal 4
  rcases fiveCases (d 1 2) with h5 | h5 | h5 | h5 | h5
  · exact False.elim (proper 1 2 0 (by decide) (by decide) (by decide) (by rw [h5, sym 1 0, h0]))
  · exact False.elim (proper 2 1 0 (by decide) (by decide) (by decide) (by rw [sym 2 1, h5, sym 2 0, h1]))
  · rcases fiveCases (d 1 3) with h6 | h6 | h6 | h6 | h6
    · exact False.elim (proper 1 3 0 (by decide) (by decide) (by decide) (by rw [h6, sym 1 0, h0]))
    · rcases fiveCases (d 1 4) with h7 | h7 | h7 | h7 | h7
      · exact False.elim (proper 1 4 0 (by decide) (by decide) (by decide) (by rw [h7, sym 1 0, h0]))
      · exact False.elim (proper 1 4 3 (by decide) (by decide) (by decide) (by rw [h7, h6]))
      · exact False.elim (proper 1 4 2 (by decide) (by decide) (by decide) (by rw [h7, h5]))
      · exact False.elim (proper 4 1 0 (by decide) (by decide) (by decide) (by rw [sym 4 1, h7, sym 4 0, h3]))
      · rcases fiveCases (d 1 5) with h8 | h8 | h8 | h8 | h8
        · exact False.elim (proper 1 5 0 (by decide) (by decide) (by decide) (by rw [h8, sym 1 0, h0]))
        · exact False.elim (proper 1 5 3 (by decide) (by decide) (by decide) (by rw [h8, h6]))
        · exact False.elim (proper 1 5 2 (by decide) (by decide) (by decide) (by rw [h8, h5]))
        · rcases fiveCases (d 2 3) with h9 | h9 | h9 | h9 | h9
          · rcases fiveCases (d 2 4) with h10 | h10 | h10 | h10 | h10
            · exact False.elim (proper 2 4 3 (by decide) (by decide) (by decide) (by rw [h10, h9]))
            · exact False.elim (proper 2 4 0 (by decide) (by decide) (by decide) (by rw [h10, sym 2 0, h1]))
            · exact False.elim (proper 2 4 1 (by decide) (by decide) (by decide) (by rw [h10, sym 2 1, h5]))
            · exact False.elim (proper 4 2 0 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 0, h3]))
            · exact False.elim (proper 4 2 1 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 1, h7]))
          · exact False.elim (proper 2 3 0 (by decide) (by decide) (by decide) (by rw [h9, sym 2 0, h1]))
          · exact False.elim (proper 3 2 0 (by decide) (by decide) (by decide) (by rw [sym 3 2, h9, sym 3 0, h2]))
          · rcases fiveCases (d 2 4) with h10 | h10 | h10 | h10 | h10
            · rcases fiveCases (d 2 5) with h11 | h11 | h11 | h11 | h11
              · exact False.elim (proper 2 5 4 (by decide) (by decide) (by decide) (by rw [h11, h10]))
              · exact False.elim (proper 2 5 0 (by decide) (by decide) (by decide) (by rw [h11, sym 2 0, h1]))
              · exact False.elim (proper 2 5 1 (by decide) (by decide) (by decide) (by rw [h11, sym 2 1, h5]))
              · exact False.elim (proper 5 2 1 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 1, h8]))
              · exact False.elim (proper 5 2 0 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 0, h4]))
            · exact False.elim (proper 2 4 0 (by decide) (by decide) (by decide) (by rw [h10, sym 2 0, h1]))
            · exact False.elim (proper 2 4 1 (by decide) (by decide) (by decide) (by rw [h10, sym 2 1, h5]))
            · exact False.elim (proper 4 2 0 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 0, h3]))
            · exact False.elim (proper 4 2 1 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 1, h7]))
          · rcases fiveCases (d 2 4) with h10 | h10 | h10 | h10 | h10
            · rcases fiveCases (d 2 5) with h11 | h11 | h11 | h11 | h11
              · exact False.elim (proper 2 5 4 (by decide) (by decide) (by decide) (by rw [h11, h10]))
              · exact False.elim (proper 2 5 0 (by decide) (by decide) (by decide) (by rw [h11, sym 2 0, h1]))
              · exact False.elim (proper 2 5 1 (by decide) (by decide) (by decide) (by rw [h11, sym 2 1, h5]))
              · exact False.elim (proper 5 2 1 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 1, h8]))
              · exact False.elim (proper 5 2 0 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 0, h4]))
            · exact False.elim (proper 2 4 0 (by decide) (by decide) (by decide) (by rw [h10, sym 2 0, h1]))
            · exact False.elim (proper 2 4 1 (by decide) (by decide) (by decide) (by rw [h10, sym 2 1, h5]))
            · exact False.elim (proper 4 2 0 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 0, h3]))
            · exact False.elim (proper 4 2 1 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 1, h7]))
        · exact False.elim (proper 5 1 0 (by decide) (by decide) (by decide) (by rw [sym 5 1, h8, sym 5 0, h4]))
    · exact False.elim (proper 3 1 0 (by decide) (by decide) (by decide) (by rw [sym 3 1, h6, sym 3 0, h2]))
    · rcases fiveCases (d 1 4) with h7 | h7 | h7 | h7 | h7
      · exact False.elim (proper 1 4 0 (by decide) (by decide) (by decide) (by rw [h7, sym 1 0, h0]))
      · rcases fiveCases (d 1 5) with h8 | h8 | h8 | h8 | h8
        · exact False.elim (proper 1 5 0 (by decide) (by decide) (by decide) (by rw [h8, sym 1 0, h0]))
        · exact False.elim (proper 1 5 4 (by decide) (by decide) (by decide) (by rw [h8, h7]))
        · exact False.elim (proper 1 5 2 (by decide) (by decide) (by decide) (by rw [h8, h5]))
        · exact False.elim (proper 1 5 3 (by decide) (by decide) (by decide) (by rw [h8, h6]))
        · exact False.elim (proper 5 1 0 (by decide) (by decide) (by decide) (by rw [sym 5 1, h8, sym 5 0, h4]))
      · exact False.elim (proper 1 4 2 (by decide) (by decide) (by decide) (by rw [h7, h5]))
      · exact False.elim (proper 4 1 0 (by decide) (by decide) (by decide) (by rw [sym 4 1, h7, sym 4 0, h3]))
      · rcases fiveCases (d 1 5) with h8 | h8 | h8 | h8 | h8
        · exact False.elim (proper 1 5 0 (by decide) (by decide) (by decide) (by rw [h8, sym 1 0, h0]))
        · rcases fiveCases (d 2 3) with h9 | h9 | h9 | h9 | h9
          · rcases fiveCases (d 2 4) with h10 | h10 | h10 | h10 | h10
            · exact False.elim (proper 2 4 3 (by decide) (by decide) (by decide) (by rw [h10, h9]))
            · exact False.elim (proper 2 4 0 (by decide) (by decide) (by decide) (by rw [h10, sym 2 0, h1]))
            · exact False.elim (proper 2 4 1 (by decide) (by decide) (by decide) (by rw [h10, sym 2 1, h5]))
            · exact False.elim (proper 4 2 0 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 0, h3]))
            · exact False.elim (proper 4 2 1 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 1, h7]))
          · exact False.elim (proper 2 3 0 (by decide) (by decide) (by decide) (by rw [h9, sym 2 0, h1]))
          · exact False.elim (proper 3 2 0 (by decide) (by decide) (by decide) (by rw [sym 3 2, h9, sym 3 0, h2]))
          · exact False.elim (proper 3 2 1 (by decide) (by decide) (by decide) (by rw [sym 3 2, h9, sym 3 1, h6]))
          · rcases fiveCases (d 2 4) with h10 | h10 | h10 | h10 | h10
            · rcases fiveCases (d 2 5) with h11 | h11 | h11 | h11 | h11
              · exact False.elim (proper 2 5 4 (by decide) (by decide) (by decide) (by rw [h11, h10]))
              · exact False.elim (proper 2 5 0 (by decide) (by decide) (by decide) (by rw [h11, sym 2 0, h1]))
              · exact False.elim (proper 2 5 1 (by decide) (by decide) (by decide) (by rw [h11, sym 2 1, h5]))
              · rcases fiveCases (d 3 4) with h12 | h12 | h12 | h12 | h12
                · exact False.elim (proper 4 3 2 (by decide) (by decide) (by decide) (by rw [sym 4 3, h12, sym 4 2, h10]))
                · rcases fiveCases (d 3 5) with h13 | h13 | h13 | h13 | h13
                  · rcases fiveCases (d 4 5) with h14 | h14 | h14 | h14 | h14
                    · exact False.elim (proper 4 5 2 (by decide) (by decide) (by decide) (by rw [h14, sym 4 2, h10]))
                    · exact False.elim (proper 5 4 1 (by decide) (by decide) (by decide) (by rw [sym 5 4, h14, sym 5 1, h8]))
                    · refine ⟨0, ?_⟩
                      intro i
                      fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10 | exact h11 | exact h12 | exact h13 | exact h14
                    · exact False.elim (proper 4 5 0 (by decide) (by decide) (by decide) (by rw [h14, sym 4 0, h3]))
                    · exact False.elim (proper 5 4 0 (by decide) (by decide) (by decide) (by rw [sym 5 4, h14, sym 5 0, h4]))
                  · exact False.elim (proper 5 3 1 (by decide) (by decide) (by decide) (by rw [sym 5 3, h13, sym 5 1, h8]))
                  · exact False.elim (proper 3 5 0 (by decide) (by decide) (by decide) (by rw [h13, sym 3 0, h2]))
                  · exact False.elim (proper 3 5 1 (by decide) (by decide) (by decide) (by rw [h13, sym 3 1, h6]))
                  · exact False.elim (proper 5 3 0 (by decide) (by decide) (by decide) (by rw [sym 5 3, h13, sym 5 0, h4]))
                · exact False.elim (proper 3 4 0 (by decide) (by decide) (by decide) (by rw [h12, sym 3 0, h2]))
                · exact False.elim (proper 4 3 0 (by decide) (by decide) (by decide) (by rw [sym 4 3, h12, sym 4 0, h3]))
                · exact False.elim (proper 4 3 1 (by decide) (by decide) (by decide) (by rw [sym 4 3, h12, sym 4 1, h7]))
              · exact False.elim (proper 5 2 0 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 0, h4]))
            · exact False.elim (proper 2 4 0 (by decide) (by decide) (by decide) (by rw [h10, sym 2 0, h1]))
            · exact False.elim (proper 2 4 1 (by decide) (by decide) (by decide) (by rw [h10, sym 2 1, h5]))
            · exact False.elim (proper 4 2 0 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 0, h3]))
            · exact False.elim (proper 4 2 1 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 1, h7]))
        · exact False.elim (proper 1 5 2 (by decide) (by decide) (by decide) (by rw [h8, h5]))
        · exact False.elim (proper 1 5 3 (by decide) (by decide) (by decide) (by rw [h8, h6]))
        · exact False.elim (proper 5 1 0 (by decide) (by decide) (by decide) (by rw [sym 5 1, h8, sym 5 0, h4]))
    · rcases fiveCases (d 1 4) with h7 | h7 | h7 | h7 | h7
      · exact False.elim (proper 1 4 0 (by decide) (by decide) (by decide) (by rw [h7, sym 1 0, h0]))
      · rcases fiveCases (d 1 5) with h8 | h8 | h8 | h8 | h8
        · exact False.elim (proper 1 5 0 (by decide) (by decide) (by decide) (by rw [h8, sym 1 0, h0]))
        · exact False.elim (proper 1 5 4 (by decide) (by decide) (by decide) (by rw [h8, h7]))
        · exact False.elim (proper 1 5 2 (by decide) (by decide) (by decide) (by rw [h8, h5]))
        · rcases fiveCases (d 2 3) with h9 | h9 | h9 | h9 | h9
          · rcases fiveCases (d 2 4) with h10 | h10 | h10 | h10 | h10
            · exact False.elim (proper 2 4 3 (by decide) (by decide) (by decide) (by rw [h10, h9]))
            · exact False.elim (proper 2 4 0 (by decide) (by decide) (by decide) (by rw [h10, sym 2 0, h1]))
            · exact False.elim (proper 2 4 1 (by decide) (by decide) (by decide) (by rw [h10, sym 2 1, h5]))
            · exact False.elim (proper 4 2 0 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 0, h3]))
            · rcases fiveCases (d 2 5) with h11 | h11 | h11 | h11 | h11
              · exact False.elim (proper 2 5 3 (by decide) (by decide) (by decide) (by rw [h11, h9]))
              · exact False.elim (proper 2 5 0 (by decide) (by decide) (by decide) (by rw [h11, sym 2 0, h1]))
              · exact False.elim (proper 2 5 1 (by decide) (by decide) (by decide) (by rw [h11, sym 2 1, h5]))
              · exact False.elim (proper 5 2 1 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 1, h8]))
              · exact False.elim (proper 5 2 0 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 0, h4]))
          · exact False.elim (proper 2 3 0 (by decide) (by decide) (by decide) (by rw [h9, sym 2 0, h1]))
          · exact False.elim (proper 3 2 0 (by decide) (by decide) (by decide) (by rw [sym 3 2, h9, sym 3 0, h2]))
          · rcases fiveCases (d 2 4) with h10 | h10 | h10 | h10 | h10
            · rcases fiveCases (d 2 5) with h11 | h11 | h11 | h11 | h11
              · exact False.elim (proper 2 5 4 (by decide) (by decide) (by decide) (by rw [h11, h10]))
              · exact False.elim (proper 2 5 0 (by decide) (by decide) (by decide) (by rw [h11, sym 2 0, h1]))
              · exact False.elim (proper 2 5 1 (by decide) (by decide) (by decide) (by rw [h11, sym 2 1, h5]))
              · exact False.elim (proper 5 2 1 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 1, h8]))
              · exact False.elim (proper 5 2 0 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 0, h4]))
            · exact False.elim (proper 2 4 0 (by decide) (by decide) (by decide) (by rw [h10, sym 2 0, h1]))
            · exact False.elim (proper 2 4 1 (by decide) (by decide) (by decide) (by rw [h10, sym 2 1, h5]))
            · exact False.elim (proper 4 2 0 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 0, h3]))
            · rcases fiveCases (d 2 5) with h11 | h11 | h11 | h11 | h11
              · rcases fiveCases (d 3 4) with h12 | h12 | h12 | h12 | h12
                · rcases fiveCases (d 3 5) with h13 | h13 | h13 | h13 | h13
                  · exact False.elim (proper 5 3 2 (by decide) (by decide) (by decide) (by rw [sym 5 3, h13, sym 5 2, h11]))
                  · rcases fiveCases (d 4 5) with h14 | h14 | h14 | h14 | h14
                    · exact False.elim (proper 5 4 2 (by decide) (by decide) (by decide) (by rw [sym 5 4, h14, sym 5 2, h11]))
                    · exact False.elim (proper 4 5 1 (by decide) (by decide) (by decide) (by rw [h14, sym 4 1, h7]))
                    · refine ⟨1, ?_⟩
                      intro i
                      fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10 | exact h11 | exact h12 | exact h13 | exact h14
                    · exact False.elim (proper 4 5 0 (by decide) (by decide) (by decide) (by rw [h14, sym 4 0, h3]))
                    · exact False.elim (proper 5 4 0 (by decide) (by decide) (by decide) (by rw [sym 5 4, h14, sym 5 0, h4]))
                  · exact False.elim (proper 3 5 0 (by decide) (by decide) (by decide) (by rw [h13, sym 3 0, h2]))
                  · exact False.elim (proper 5 3 1 (by decide) (by decide) (by decide) (by rw [sym 5 3, h13, sym 5 1, h8]))
                  · exact False.elim (proper 5 3 0 (by decide) (by decide) (by decide) (by rw [sym 5 3, h13, sym 5 0, h4]))
                · exact False.elim (proper 4 3 1 (by decide) (by decide) (by decide) (by rw [sym 4 3, h12, sym 4 1, h7]))
                · exact False.elim (proper 3 4 0 (by decide) (by decide) (by decide) (by rw [h12, sym 3 0, h2]))
                · exact False.elim (proper 4 3 0 (by decide) (by decide) (by decide) (by rw [sym 4 3, h12, sym 4 0, h3]))
                · exact False.elim (proper 3 4 1 (by decide) (by decide) (by decide) (by rw [h12, sym 3 1, h6]))
              · exact False.elim (proper 2 5 0 (by decide) (by decide) (by decide) (by rw [h11, sym 2 0, h1]))
              · exact False.elim (proper 2 5 1 (by decide) (by decide) (by decide) (by rw [h11, sym 2 1, h5]))
              · exact False.elim (proper 5 2 1 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 1, h8]))
              · exact False.elim (proper 5 2 0 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 0, h4]))
          · exact False.elim (proper 3 2 1 (by decide) (by decide) (by decide) (by rw [sym 3 2, h9, sym 3 1, h6]))
        · exact False.elim (proper 5 1 0 (by decide) (by decide) (by decide) (by rw [sym 5 1, h8, sym 5 0, h4]))
      · exact False.elim (proper 1 4 2 (by decide) (by decide) (by decide) (by rw [h7, h5]))
      · exact False.elim (proper 4 1 0 (by decide) (by decide) (by decide) (by rw [sym 4 1, h7, sym 4 0, h3]))
      · exact False.elim (proper 1 4 3 (by decide) (by decide) (by decide) (by rw [h7, h6]))
  · rcases fiveCases (d 1 3) with h6 | h6 | h6 | h6 | h6
    · exact False.elim (proper 1 3 0 (by decide) (by decide) (by decide) (by rw [h6, sym 1 0, h0]))
    · rcases fiveCases (d 1 4) with h7 | h7 | h7 | h7 | h7
      · exact False.elim (proper 1 4 0 (by decide) (by decide) (by decide) (by rw [h7, sym 1 0, h0]))
      · exact False.elim (proper 1 4 3 (by decide) (by decide) (by decide) (by rw [h7, h6]))
      · rcases fiveCases (d 1 5) with h8 | h8 | h8 | h8 | h8
        · exact False.elim (proper 1 5 0 (by decide) (by decide) (by decide) (by rw [h8, sym 1 0, h0]))
        · exact False.elim (proper 1 5 3 (by decide) (by decide) (by decide) (by rw [h8, h6]))
        · exact False.elim (proper 1 5 4 (by decide) (by decide) (by decide) (by rw [h8, h7]))
        · exact False.elim (proper 1 5 2 (by decide) (by decide) (by decide) (by rw [h8, h5]))
        · exact False.elim (proper 5 1 0 (by decide) (by decide) (by decide) (by rw [sym 5 1, h8, sym 5 0, h4]))
      · exact False.elim (proper 4 1 0 (by decide) (by decide) (by decide) (by rw [sym 4 1, h7, sym 4 0, h3]))
      · rcases fiveCases (d 1 5) with h8 | h8 | h8 | h8 | h8
        · exact False.elim (proper 1 5 0 (by decide) (by decide) (by decide) (by rw [h8, sym 1 0, h0]))
        · exact False.elim (proper 1 5 3 (by decide) (by decide) (by decide) (by rw [h8, h6]))
        · rcases fiveCases (d 2 3) with h9 | h9 | h9 | h9 | h9
          · rcases fiveCases (d 2 4) with h10 | h10 | h10 | h10 | h10
            · exact False.elim (proper 2 4 3 (by decide) (by decide) (by decide) (by rw [h10, h9]))
            · exact False.elim (proper 2 4 0 (by decide) (by decide) (by decide) (by rw [h10, sym 2 0, h1]))
            · rcases fiveCases (d 2 5) with h11 | h11 | h11 | h11 | h11
              · exact False.elim (proper 2 5 3 (by decide) (by decide) (by decide) (by rw [h11, h9]))
              · exact False.elim (proper 2 5 0 (by decide) (by decide) (by decide) (by rw [h11, sym 2 0, h1]))
              · exact False.elim (proper 5 2 1 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 1, h8]))
              · exact False.elim (proper 2 5 1 (by decide) (by decide) (by decide) (by rw [h11, sym 2 1, h5]))
              · exact False.elim (proper 5 2 0 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 0, h4]))
            · exact False.elim (proper 4 2 0 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 0, h3]))
            · exact False.elim (proper 4 2 1 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 1, h7]))
          · exact False.elim (proper 2 3 0 (by decide) (by decide) (by decide) (by rw [h9, sym 2 0, h1]))
          · exact False.elim (proper 3 2 0 (by decide) (by decide) (by decide) (by rw [sym 3 2, h9, sym 3 0, h2]))
          · exact False.elim (proper 2 3 1 (by decide) (by decide) (by decide) (by rw [h9, sym 2 1, h5]))
          · rcases fiveCases (d 2 4) with h10 | h10 | h10 | h10 | h10
            · rcases fiveCases (d 2 5) with h11 | h11 | h11 | h11 | h11
              · exact False.elim (proper 2 5 4 (by decide) (by decide) (by decide) (by rw [h11, h10]))
              · exact False.elim (proper 2 5 0 (by decide) (by decide) (by decide) (by rw [h11, sym 2 0, h1]))
              · exact False.elim (proper 5 2 1 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 1, h8]))
              · exact False.elim (proper 2 5 1 (by decide) (by decide) (by decide) (by rw [h11, sym 2 1, h5]))
              · exact False.elim (proper 5 2 0 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 0, h4]))
            · exact False.elim (proper 2 4 0 (by decide) (by decide) (by decide) (by rw [h10, sym 2 0, h1]))
            · rcases fiveCases (d 2 5) with h11 | h11 | h11 | h11 | h11
              · rcases fiveCases (d 3 4) with h12 | h12 | h12 | h12 | h12
                · rcases fiveCases (d 3 5) with h13 | h13 | h13 | h13 | h13
                  · exact False.elim (proper 5 3 2 (by decide) (by decide) (by decide) (by rw [sym 5 3, h13, sym 5 2, h11]))
                  · exact False.elim (proper 3 5 1 (by decide) (by decide) (by decide) (by rw [h13, sym 3 1, h6]))
                  · exact False.elim (proper 3 5 0 (by decide) (by decide) (by decide) (by rw [h13, sym 3 0, h2]))
                  · rcases fiveCases (d 4 5) with h14 | h14 | h14 | h14 | h14
                    · exact False.elim (proper 5 4 2 (by decide) (by decide) (by decide) (by rw [sym 5 4, h14, sym 5 2, h11]))
                    · refine ⟨2, ?_⟩
                      intro i
                      fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10 | exact h11 | exact h12 | exact h13 | exact h14
                    · exact False.elim (proper 5 4 1 (by decide) (by decide) (by decide) (by rw [sym 5 4, h14, sym 5 1, h8]))
                    · exact False.elim (proper 4 5 0 (by decide) (by decide) (by decide) (by rw [h14, sym 4 0, h3]))
                    · exact False.elim (proper 5 4 0 (by decide) (by decide) (by decide) (by rw [sym 5 4, h14, sym 5 0, h4]))
                  · exact False.elim (proper 5 3 0 (by decide) (by decide) (by decide) (by rw [sym 5 3, h13, sym 5 0, h4]))
                · exact False.elim (proper 3 4 1 (by decide) (by decide) (by decide) (by rw [h12, sym 3 1, h6]))
                · exact False.elim (proper 3 4 0 (by decide) (by decide) (by decide) (by rw [h12, sym 3 0, h2]))
                · exact False.elim (proper 4 3 0 (by decide) (by decide) (by decide) (by rw [sym 4 3, h12, sym 4 0, h3]))
                · exact False.elim (proper 4 3 1 (by decide) (by decide) (by decide) (by rw [sym 4 3, h12, sym 4 1, h7]))
              · exact False.elim (proper 2 5 0 (by decide) (by decide) (by decide) (by rw [h11, sym 2 0, h1]))
              · exact False.elim (proper 5 2 1 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 1, h8]))
              · exact False.elim (proper 2 5 1 (by decide) (by decide) (by decide) (by rw [h11, sym 2 1, h5]))
              · exact False.elim (proper 5 2 0 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 0, h4]))
            · exact False.elim (proper 4 2 0 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 0, h3]))
            · exact False.elim (proper 4 2 1 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 1, h7]))
        · exact False.elim (proper 1 5 2 (by decide) (by decide) (by decide) (by rw [h8, h5]))
        · exact False.elim (proper 5 1 0 (by decide) (by decide) (by decide) (by rw [sym 5 1, h8, sym 5 0, h4]))
    · exact False.elim (proper 3 1 0 (by decide) (by decide) (by decide) (by rw [sym 3 1, h6, sym 3 0, h2]))
    · exact False.elim (proper 1 3 2 (by decide) (by decide) (by decide) (by rw [h6, h5]))
    · rcases fiveCases (d 1 4) with h7 | h7 | h7 | h7 | h7
      · exact False.elim (proper 1 4 0 (by decide) (by decide) (by decide) (by rw [h7, sym 1 0, h0]))
      · rcases fiveCases (d 1 5) with h8 | h8 | h8 | h8 | h8
        · exact False.elim (proper 1 5 0 (by decide) (by decide) (by decide) (by rw [h8, sym 1 0, h0]))
        · exact False.elim (proper 1 5 4 (by decide) (by decide) (by decide) (by rw [h8, h7]))
        · rcases fiveCases (d 2 3) with h9 | h9 | h9 | h9 | h9
          · rcases fiveCases (d 2 4) with h10 | h10 | h10 | h10 | h10
            · exact False.elim (proper 2 4 3 (by decide) (by decide) (by decide) (by rw [h10, h9]))
            · exact False.elim (proper 2 4 0 (by decide) (by decide) (by decide) (by rw [h10, sym 2 0, h1]))
            · rcases fiveCases (d 2 5) with h11 | h11 | h11 | h11 | h11
              · exact False.elim (proper 2 5 3 (by decide) (by decide) (by decide) (by rw [h11, h9]))
              · exact False.elim (proper 2 5 0 (by decide) (by decide) (by decide) (by rw [h11, sym 2 0, h1]))
              · exact False.elim (proper 5 2 1 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 1, h8]))
              · exact False.elim (proper 2 5 1 (by decide) (by decide) (by decide) (by rw [h11, sym 2 1, h5]))
              · exact False.elim (proper 5 2 0 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 0, h4]))
            · exact False.elim (proper 4 2 0 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 0, h3]))
            · rcases fiveCases (d 2 5) with h11 | h11 | h11 | h11 | h11
              · exact False.elim (proper 2 5 3 (by decide) (by decide) (by decide) (by rw [h11, h9]))
              · exact False.elim (proper 2 5 0 (by decide) (by decide) (by decide) (by rw [h11, sym 2 0, h1]))
              · exact False.elim (proper 5 2 1 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 1, h8]))
              · exact False.elim (proper 2 5 1 (by decide) (by decide) (by decide) (by rw [h11, sym 2 1, h5]))
              · exact False.elim (proper 5 2 0 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 0, h4]))
          · exact False.elim (proper 2 3 0 (by decide) (by decide) (by decide) (by rw [h9, sym 2 0, h1]))
          · exact False.elim (proper 3 2 0 (by decide) (by decide) (by decide) (by rw [sym 3 2, h9, sym 3 0, h2]))
          · exact False.elim (proper 2 3 1 (by decide) (by decide) (by decide) (by rw [h9, sym 2 1, h5]))
          · exact False.elim (proper 3 2 1 (by decide) (by decide) (by decide) (by rw [sym 3 2, h9, sym 3 1, h6]))
        · exact False.elim (proper 1 5 2 (by decide) (by decide) (by decide) (by rw [h8, h5]))
        · exact False.elim (proper 5 1 0 (by decide) (by decide) (by decide) (by rw [sym 5 1, h8, sym 5 0, h4]))
      · rcases fiveCases (d 1 5) with h8 | h8 | h8 | h8 | h8
        · exact False.elim (proper 1 5 0 (by decide) (by decide) (by decide) (by rw [h8, sym 1 0, h0]))
        · rcases fiveCases (d 2 3) with h9 | h9 | h9 | h9 | h9
          · rcases fiveCases (d 2 4) with h10 | h10 | h10 | h10 | h10
            · exact False.elim (proper 2 4 3 (by decide) (by decide) (by decide) (by rw [h10, h9]))
            · exact False.elim (proper 2 4 0 (by decide) (by decide) (by decide) (by rw [h10, sym 2 0, h1]))
            · exact False.elim (proper 4 2 1 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 1, h7]))
            · exact False.elim (proper 4 2 0 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 0, h3]))
            · rcases fiveCases (d 2 5) with h11 | h11 | h11 | h11 | h11
              · exact False.elim (proper 2 5 3 (by decide) (by decide) (by decide) (by rw [h11, h9]))
              · exact False.elim (proper 2 5 0 (by decide) (by decide) (by decide) (by rw [h11, sym 2 0, h1]))
              · rcases fiveCases (d 3 4) with h12 | h12 | h12 | h12 | h12
                · exact False.elim (proper 3 4 2 (by decide) (by decide) (by decide) (by rw [h12, sym 3 2, h9]))
                · rcases fiveCases (d 3 5) with h13 | h13 | h13 | h13 | h13
                  · exact False.elim (proper 3 5 2 (by decide) (by decide) (by decide) (by rw [h13, sym 3 2, h9]))
                  · exact False.elim (proper 5 3 1 (by decide) (by decide) (by decide) (by rw [sym 5 3, h13, sym 5 1, h8]))
                  · exact False.elim (proper 3 5 0 (by decide) (by decide) (by decide) (by rw [h13, sym 3 0, h2]))
                  · rcases fiveCases (d 4 5) with h14 | h14 | h14 | h14 | h14
                    · refine ⟨3, ?_⟩
                      intro i
                      fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10 | exact h11 | exact h12 | exact h13 | exact h14
                    · exact False.elim (proper 5 4 1 (by decide) (by decide) (by decide) (by rw [sym 5 4, h14, sym 5 1, h8]))
                    · exact False.elim (proper 4 5 1 (by decide) (by decide) (by decide) (by rw [h14, sym 4 1, h7]))
                    · exact False.elim (proper 4 5 0 (by decide) (by decide) (by decide) (by rw [h14, sym 4 0, h3]))
                    · exact False.elim (proper 5 4 0 (by decide) (by decide) (by decide) (by rw [sym 5 4, h14, sym 5 0, h4]))
                  · exact False.elim (proper 5 3 0 (by decide) (by decide) (by decide) (by rw [sym 5 3, h13, sym 5 0, h4]))
                · exact False.elim (proper 3 4 0 (by decide) (by decide) (by decide) (by rw [h12, sym 3 0, h2]))
                · exact False.elim (proper 4 3 0 (by decide) (by decide) (by decide) (by rw [sym 4 3, h12, sym 4 0, h3]))
                · exact False.elim (proper 3 4 1 (by decide) (by decide) (by decide) (by rw [h12, sym 3 1, h6]))
              · exact False.elim (proper 2 5 1 (by decide) (by decide) (by decide) (by rw [h11, sym 2 1, h5]))
              · exact False.elim (proper 5 2 0 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 0, h4]))
          · exact False.elim (proper 2 3 0 (by decide) (by decide) (by decide) (by rw [h9, sym 2 0, h1]))
          · exact False.elim (proper 3 2 0 (by decide) (by decide) (by decide) (by rw [sym 3 2, h9, sym 3 0, h2]))
          · exact False.elim (proper 2 3 1 (by decide) (by decide) (by decide) (by rw [h9, sym 2 1, h5]))
          · exact False.elim (proper 3 2 1 (by decide) (by decide) (by decide) (by rw [sym 3 2, h9, sym 3 1, h6]))
        · exact False.elim (proper 1 5 4 (by decide) (by decide) (by decide) (by rw [h8, h7]))
        · exact False.elim (proper 1 5 2 (by decide) (by decide) (by decide) (by rw [h8, h5]))
        · exact False.elim (proper 5 1 0 (by decide) (by decide) (by decide) (by rw [sym 5 1, h8, sym 5 0, h4]))
      · exact False.elim (proper 4 1 0 (by decide) (by decide) (by decide) (by rw [sym 4 1, h7, sym 4 0, h3]))
      · exact False.elim (proper 1 4 3 (by decide) (by decide) (by decide) (by rw [h7, h6]))
  · rcases fiveCases (d 1 3) with h6 | h6 | h6 | h6 | h6
    · exact False.elim (proper 1 3 0 (by decide) (by decide) (by decide) (by rw [h6, sym 1 0, h0]))
    · rcases fiveCases (d 1 4) with h7 | h7 | h7 | h7 | h7
      · exact False.elim (proper 1 4 0 (by decide) (by decide) (by decide) (by rw [h7, sym 1 0, h0]))
      · exact False.elim (proper 1 4 3 (by decide) (by decide) (by decide) (by rw [h7, h6]))
      · rcases fiveCases (d 1 5) with h8 | h8 | h8 | h8 | h8
        · exact False.elim (proper 1 5 0 (by decide) (by decide) (by decide) (by rw [h8, sym 1 0, h0]))
        · exact False.elim (proper 1 5 3 (by decide) (by decide) (by decide) (by rw [h8, h6]))
        · exact False.elim (proper 1 5 4 (by decide) (by decide) (by decide) (by rw [h8, h7]))
        · rcases fiveCases (d 2 3) with h9 | h9 | h9 | h9 | h9
          · rcases fiveCases (d 2 4) with h10 | h10 | h10 | h10 | h10
            · exact False.elim (proper 2 4 3 (by decide) (by decide) (by decide) (by rw [h10, h9]))
            · exact False.elim (proper 2 4 0 (by decide) (by decide) (by decide) (by rw [h10, sym 2 0, h1]))
            · exact False.elim (proper 4 2 1 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 1, h7]))
            · exact False.elim (proper 4 2 0 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 0, h3]))
            · exact False.elim (proper 2 4 1 (by decide) (by decide) (by decide) (by rw [h10, sym 2 1, h5]))
          · exact False.elim (proper 2 3 0 (by decide) (by decide) (by decide) (by rw [h9, sym 2 0, h1]))
          · exact False.elim (proper 3 2 0 (by decide) (by decide) (by decide) (by rw [sym 3 2, h9, sym 3 0, h2]))
          · rcases fiveCases (d 2 4) with h10 | h10 | h10 | h10 | h10
            · rcases fiveCases (d 2 5) with h11 | h11 | h11 | h11 | h11
              · exact False.elim (proper 2 5 4 (by decide) (by decide) (by decide) (by rw [h11, h10]))
              · exact False.elim (proper 2 5 0 (by decide) (by decide) (by decide) (by rw [h11, sym 2 0, h1]))
              · rcases fiveCases (d 3 4) with h12 | h12 | h12 | h12 | h12
                · exact False.elim (proper 4 3 2 (by decide) (by decide) (by decide) (by rw [sym 4 3, h12, sym 4 2, h10]))
                · exact False.elim (proper 3 4 1 (by decide) (by decide) (by decide) (by rw [h12, sym 3 1, h6]))
                · exact False.elim (proper 3 4 0 (by decide) (by decide) (by decide) (by rw [h12, sym 3 0, h2]))
                · exact False.elim (proper 4 3 0 (by decide) (by decide) (by decide) (by rw [sym 4 3, h12, sym 4 0, h3]))
                · rcases fiveCases (d 3 5) with h13 | h13 | h13 | h13 | h13
                  · rcases fiveCases (d 4 5) with h14 | h14 | h14 | h14 | h14
                    · exact False.elim (proper 4 5 2 (by decide) (by decide) (by decide) (by rw [h14, sym 4 2, h10]))
                    · refine ⟨4, ?_⟩
                      intro i
                      fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10 | exact h11 | exact h12 | exact h13 | exact h14
                    · exact False.elim (proper 4 5 1 (by decide) (by decide) (by decide) (by rw [h14, sym 4 1, h7]))
                    · exact False.elim (proper 4 5 0 (by decide) (by decide) (by decide) (by rw [h14, sym 4 0, h3]))
                    · exact False.elim (proper 5 4 0 (by decide) (by decide) (by decide) (by rw [sym 5 4, h14, sym 5 0, h4]))
                  · exact False.elim (proper 3 5 1 (by decide) (by decide) (by decide) (by rw [h13, sym 3 1, h6]))
                  · exact False.elim (proper 3 5 0 (by decide) (by decide) (by decide) (by rw [h13, sym 3 0, h2]))
                  · exact False.elim (proper 5 3 1 (by decide) (by decide) (by decide) (by rw [sym 5 3, h13, sym 5 1, h8]))
                  · exact False.elim (proper 5 3 0 (by decide) (by decide) (by decide) (by rw [sym 5 3, h13, sym 5 0, h4]))
              · exact False.elim (proper 5 2 1 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 1, h8]))
              · exact False.elim (proper 5 2 0 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 0, h4]))
            · exact False.elim (proper 2 4 0 (by decide) (by decide) (by decide) (by rw [h10, sym 2 0, h1]))
            · exact False.elim (proper 4 2 1 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 1, h7]))
            · exact False.elim (proper 4 2 0 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 0, h3]))
            · exact False.elim (proper 2 4 1 (by decide) (by decide) (by decide) (by rw [h10, sym 2 1, h5]))
          · exact False.elim (proper 2 3 1 (by decide) (by decide) (by decide) (by rw [h9, sym 2 1, h5]))
        · exact False.elim (proper 5 1 0 (by decide) (by decide) (by decide) (by rw [sym 5 1, h8, sym 5 0, h4]))
      · exact False.elim (proper 4 1 0 (by decide) (by decide) (by decide) (by rw [sym 4 1, h7, sym 4 0, h3]))
      · exact False.elim (proper 1 4 2 (by decide) (by decide) (by decide) (by rw [h7, h5]))
    · exact False.elim (proper 3 1 0 (by decide) (by decide) (by decide) (by rw [sym 3 1, h6, sym 3 0, h2]))
    · rcases fiveCases (d 1 4) with h7 | h7 | h7 | h7 | h7
      · exact False.elim (proper 1 4 0 (by decide) (by decide) (by decide) (by rw [h7, sym 1 0, h0]))
      · rcases fiveCases (d 1 5) with h8 | h8 | h8 | h8 | h8
        · exact False.elim (proper 1 5 0 (by decide) (by decide) (by decide) (by rw [h8, sym 1 0, h0]))
        · exact False.elim (proper 1 5 4 (by decide) (by decide) (by decide) (by rw [h8, h7]))
        · rcases fiveCases (d 2 3) with h9 | h9 | h9 | h9 | h9
          · rcases fiveCases (d 2 4) with h10 | h10 | h10 | h10 | h10
            · exact False.elim (proper 2 4 3 (by decide) (by decide) (by decide) (by rw [h10, h9]))
            · exact False.elim (proper 2 4 0 (by decide) (by decide) (by decide) (by rw [h10, sym 2 0, h1]))
            · rcases fiveCases (d 2 5) with h11 | h11 | h11 | h11 | h11
              · exact False.elim (proper 2 5 3 (by decide) (by decide) (by decide) (by rw [h11, h9]))
              · exact False.elim (proper 2 5 0 (by decide) (by decide) (by decide) (by rw [h11, sym 2 0, h1]))
              · exact False.elim (proper 5 2 1 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 1, h8]))
              · rcases fiveCases (d 3 4) with h12 | h12 | h12 | h12 | h12
                · exact False.elim (proper 3 4 2 (by decide) (by decide) (by decide) (by rw [h12, sym 3 2, h9]))
                · exact False.elim (proper 4 3 1 (by decide) (by decide) (by decide) (by rw [sym 4 3, h12, sym 4 1, h7]))
                · exact False.elim (proper 3 4 0 (by decide) (by decide) (by decide) (by rw [h12, sym 3 0, h2]))
                · exact False.elim (proper 4 3 0 (by decide) (by decide) (by decide) (by rw [sym 4 3, h12, sym 4 0, h3]))
                · rcases fiveCases (d 3 5) with h13 | h13 | h13 | h13 | h13
                  · exact False.elim (proper 3 5 2 (by decide) (by decide) (by decide) (by rw [h13, sym 3 2, h9]))
                  · rcases fiveCases (d 4 5) with h14 | h14 | h14 | h14 | h14
                    · refine ⟨5, ?_⟩
                      intro i
                      fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10 | exact h11 | exact h12 | exact h13 | exact h14
                    · exact False.elim (proper 4 5 1 (by decide) (by decide) (by decide) (by rw [h14, sym 4 1, h7]))
                    · exact False.elim (proper 5 4 1 (by decide) (by decide) (by decide) (by rw [sym 5 4, h14, sym 5 1, h8]))
                    · exact False.elim (proper 4 5 0 (by decide) (by decide) (by decide) (by rw [h14, sym 4 0, h3]))
                    · exact False.elim (proper 5 4 0 (by decide) (by decide) (by decide) (by rw [sym 5 4, h14, sym 5 0, h4]))
                  · exact False.elim (proper 3 5 0 (by decide) (by decide) (by decide) (by rw [h13, sym 3 0, h2]))
                  · exact False.elim (proper 3 5 1 (by decide) (by decide) (by decide) (by rw [h13, sym 3 1, h6]))
                  · exact False.elim (proper 5 3 0 (by decide) (by decide) (by decide) (by rw [sym 5 3, h13, sym 5 0, h4]))
              · exact False.elim (proper 5 2 0 (by decide) (by decide) (by decide) (by rw [sym 5 2, h11, sym 5 0, h4]))
            · exact False.elim (proper 4 2 0 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 0, h3]))
            · exact False.elim (proper 2 4 1 (by decide) (by decide) (by decide) (by rw [h10, sym 2 1, h5]))
          · exact False.elim (proper 2 3 0 (by decide) (by decide) (by decide) (by rw [h9, sym 2 0, h1]))
          · exact False.elim (proper 3 2 0 (by decide) (by decide) (by decide) (by rw [sym 3 2, h9, sym 3 0, h2]))
          · exact False.elim (proper 3 2 1 (by decide) (by decide) (by decide) (by rw [sym 3 2, h9, sym 3 1, h6]))
          · exact False.elim (proper 2 3 1 (by decide) (by decide) (by decide) (by rw [h9, sym 2 1, h5]))
        · exact False.elim (proper 1 5 3 (by decide) (by decide) (by decide) (by rw [h8, h6]))
        · exact False.elim (proper 5 1 0 (by decide) (by decide) (by decide) (by rw [sym 5 1, h8, sym 5 0, h4]))
      · rcases fiveCases (d 1 5) with h8 | h8 | h8 | h8 | h8
        · exact False.elim (proper 1 5 0 (by decide) (by decide) (by decide) (by rw [h8, sym 1 0, h0]))
        · rcases fiveCases (d 2 3) with h9 | h9 | h9 | h9 | h9
          · rcases fiveCases (d 2 4) with h10 | h10 | h10 | h10 | h10
            · exact False.elim (proper 2 4 3 (by decide) (by decide) (by decide) (by rw [h10, h9]))
            · exact False.elim (proper 2 4 0 (by decide) (by decide) (by decide) (by rw [h10, sym 2 0, h1]))
            · exact False.elim (proper 4 2 1 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 1, h7]))
            · exact False.elim (proper 4 2 0 (by decide) (by decide) (by decide) (by rw [sym 4 2, h10, sym 4 0, h3]))
            · exact False.elim (proper 2 4 1 (by decide) (by decide) (by decide) (by rw [h10, sym 2 1, h5]))
          · exact False.elim (proper 2 3 0 (by decide) (by decide) (by decide) (by rw [h9, sym 2 0, h1]))
          · exact False.elim (proper 3 2 0 (by decide) (by decide) (by decide) (by rw [sym 3 2, h9, sym 3 0, h2]))
          · exact False.elim (proper 3 2 1 (by decide) (by decide) (by decide) (by rw [sym 3 2, h9, sym 3 1, h6]))
          · exact False.elim (proper 2 3 1 (by decide) (by decide) (by decide) (by rw [h9, sym 2 1, h5]))
        · exact False.elim (proper 1 5 4 (by decide) (by decide) (by decide) (by rw [h8, h7]))
        · exact False.elim (proper 1 5 3 (by decide) (by decide) (by decide) (by rw [h8, h6]))
        · exact False.elim (proper 5 1 0 (by decide) (by decide) (by decide) (by rw [sym 5 1, h8, sym 5 0, h4]))
      · exact False.elim (proper 4 1 0 (by decide) (by decide) (by decide) (by rw [sym 4 1, h7, sym 4 0, h3]))
      · exact False.elim (proper 1 4 2 (by decide) (by decide) (by decide) (by rw [h7, h5]))
    · exact False.elim (proper 1 3 2 (by decide) (by decide) (by decide) (by rw [h6, h5]))


private theorem verticesSorted : ∀ i : Fin 15, (edgeVertices i).1 < (edgeVertices i).2 := by decide

private theorem verticesInjective : Function.Injective edgeVertices := by
  have h : ∀ i j : Fin 15, edgeVertices i = edgeVertices j → i = j := by decide
  exact h

private theorem catalogDisjoint :
    ∀ s : Fin 6, ∀ t u : Fin 3, t ≠ u → Disjoint (treeSet s t) (treeSet s u) := by decide

private theorem catalogRainbow :
    ∀ s : Fin 6, ∀ t : Fin 3, ∀ c : Fin 5,
    ∃! i : Fin 15, i ∈ treeSet s t ∧ palette s i = c := by
  have hb : ∀ s t c, ((treeSet s t).filter (fun i => palette s i = c)).card = 1 := by decide
  intro s t c
  simpa only [Finset.mem_filter] using Finset.card_eq_one_iff_existsUnique.mp (hb s t c)

set_option maxRecDepth 4096 in
private theorem catalogDepth :
    ∀ s : Fin 6, ∀ t : Fin 3, ∀ v : Fin 6, v ≠ 0 →
      ∃ u : Fin 6, depth s t u < depth s t v ∧
      ∃ i ∈ treeSet s t,
        edgeVertices i = (v,u) ∨ edgeVertices i = (u,v) := by decide

private abbrev Edge := {q : Fin 6 × Fin 6 // q.1 < q.2}

private def imageEdge (e : Equiv.Perm (Fin 6)) (i : Fin 15) : Edge :=
  let a := e (edgeVertices i).1
  let b := e (edgeVertices i).2
  if h : a < b then ⟨(a,b),h⟩
  else ⟨(b,a), lt_of_le_of_ne (le_of_not_gt h)
    (fun h' => (verticesSorted i).ne (e.injective h'.symm))⟩

private theorem imageEdge_cases (e : Equiv.Perm (Fin 6)) (i : Fin 15) :
    (imageEdge e i).val = (e (edgeVertices i).1, e (edgeVertices i).2) ∨
    (imageEdge e i).val = (e (edgeVertices i).2, e (edgeVertices i).1) := by
  unfold imageEdge
  dsimp only
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem imageEdge_injective (e : Equiv.Perm (Fin 6)) : Function.Injective (imageEdge e) := by
  intro i j hij
  have h := congrArg Subtype.val hij
  obtain h₁ | h₁ := imageEdge_cases e i <;> obtain h₂ | h₂ := imageEdge_cases e j
  all_goals rw [h₁,h₂,Prod.mk.injEq] at h
  · exact verticesInjective (Prod.ext (e.injective h.1) (e.injective h.2))
  · have h₁ := e.injective h.1
    have h₂ := e.injective h.2
    have h₃ := verticesSorted i
    rw [h₁,h₂] at h₃
    exact (lt_asymm h₃ (verticesSorted j)).elim
  · have h₁ := e.injective h.1
    have h₂ := e.injective h.2
    have h₃ := verticesSorted i
    rw [h₁,h₂] at h₃
    exact (lt_asymm h₃ (verticesSorted j)).elim
  · exact verticesInjective (Prod.ext (e.injective h.2) (e.injective h.1))

theorem target_bound : BrualdiHollingsworthM3K6RainbowTreesBound (3) := by
  refine ⟨le_rfl, ?_⟩
  intro col hSym hFactor
  classical
  let adj (c : Fin 5) := Classical.choose (hFactor 0 c).exists
  have ha (c : Fin 5) : adj c ≠ 0 ∧ col 0 (adj c) = c :=
    Classical.choose_spec (hFactor 0 c).exists
  let perm : Fin 6 → Fin 6 := Fin.cases 0 adj
  have hinj : Function.Injective perm := by
    intro u
    refine Fin.cases (motive := fun a => ∀ b, perm a = perm b → a = b) ?_ ?_ u
    · intro b
      refine Fin.cases (motive := fun b => perm 0 = perm b → 0 = b) ?_ ?_ b
      · intro _
        rfl
      · intro v h
        exact ((ha v).1 (show adj v = 0 from h.symm)).elim
    · intro u b
      refine Fin.cases (motive := fun b => perm u.succ = perm b → u.succ = b) ?_ ?_ b
      · intro h
        exact ((ha u).1 (show adj u = 0 from h)).elim
      · intro v h
        have he : adj u = adj v := h
        exact congrArg Fin.succ ((ha u).2.symm.trans (by rw [he, (ha v).2]))
  let e : Equiv.Perm (Fin 6) := Equiv.ofBijective perm ⟨hinj,Finite.surjective_of_injective hinj⟩
  let d (u v : Fin 6) := col (e u) (e v)
  have hs (u v) : d u v = d v u := hSym _ _
  have hproper (u v w) (h₁ : v ≠ u) (h₂ : w ≠ u) (h₃ : v ≠ w) : d u v ≠ d u w := by
    intro he
    apply h₃
    apply e.injective
    exact (hFactor (e u) (d u v)).unique ⟨e.injective.ne h₁, rfl⟩ ⟨e.injective.ne h₂, he.symm⟩
  have hn (c : Fin 5) : d 0 c.succ = c := (ha c).2
  obtain ⟨s,hspec⟩ := normalizedCatalog d hs hproper hn
  let f : Fin 15 ↪ Edge := ⟨imageEdge e, imageEdge_injective e⟩
  let sub (t : Fin 3) := (treeSet s t).map f
  have hcolor (i : Fin 15) : col (f i).val.1 (f i).val.2 = palette s i := by
    change col (imageEdge e i).val.1 (imageEdge e i).val.2 = _
    obtain hh | hh := imageEdge_cases e i
    · rw [hh]; exact hspec i
    · rw [hh, hSym]; exact hspec i
  refine ⟨3, sub, le_rfl, ?_, ?_, ?_⟩
  · intro t u hne
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨i,hi,hei⟩ := Finset.mem_map.mp ha
    obtain ⟨j,hj,hej⟩ := Finset.mem_map.mp hb
    have h : i = j := f.injective (hei.trans hej.symm)
    subst j
    exact Finset.disjoint_left.mp (catalogDisjoint s t u hne) hi hj
  · intro t c
    obtain ⟨i,⟨hi,hic⟩,huniq⟩ := catalogRainbow s t c
    refine ⟨f i, ⟨Finset.mem_map.mpr ⟨i,hi,rfl⟩, (hcolor i).trans hic⟩, ?_⟩
    intro a ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp ha.1
    exact congrArg f (huniq j ⟨hj, (hcolor j).symm.trans ha.2⟩)
  · intro t u v
    let R (a b : Fin 6) := ∃ q ∈ sub t,
      (q.val.1 = a ∧ q.val.2 = b) ∨ (q.val.1 = b ∧ q.val.2 = a)
    have : Std.Symm R := ⟨fun a b ⟨q,hq,he⟩ => ⟨q,hq,he.symm⟩⟩
    have root (n : ℕ) (a : Fin 6) (hn : depth s t a = n) :
        Relation.ReflTransGen R (e a) (e 0) := by
      induction n using Nat.strong_induction_on generalizing a with
      | ind n ih =>
        by_cases ha : a = 0
        · subst a
          exact .refl
        · obtain ⟨b,hb,i,hi,hpair⟩ := catalogDepth s t a ha
          have hstep : R (e a) (e b) := by
            refine ⟨f i, Finset.mem_map.mpr ⟨i,hi,rfl⟩, ?_⟩
            change (imageEdge e i).val.1 = e a ∧ (imageEdge e i).val.2 = e b ∨
              (imageEdge e i).val.1 = e b ∧ (imageEdge e i).val.2 = e a
            rcases imageEdge_cases e i with h | h <;> rw [h] <;>
              rcases hpair with hh | hh <;> simp [hh]
          exact (ih _ (hb.trans_eq hn) b rfl).head hstep
    change Relation.ReflTransGen R u v
    have h₁ := root _ (e.symm u) rfl
    have h₂ := root _ (e.symm v) rfl
    simpa only [Equiv.apply_symm_apply] using h₁.trans (symm h₂)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MolsOrder10MaxKnownCountBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MolsOrder10MaxKnownCountBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mo/mols-order-10-max-known-count/ (exclude .lake/) -/

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Maximum Certified Number of Pairwise Orthogonal Latin Squares of Order 10 (N(10) ≥ C) (`mols-order-10-max-known-count`):
    Largest integer C for which C pairwise orthogonal 10x10 Latin squares exist. -/
def MolsOrder10MaxKnownCountBound (C : ℝ) : Prop :=
  ∃ (k : ℕ) (L : Fin k → Fin 10 → Fin 10 → Fin 10),
    C ≤ (k : ℝ) ∧
    (∀ r : Fin k, (∀ i : Fin 10, Function.Bijective (fun j => L r i j)) ∧
                  (∀ j : Fin 10, Function.Bijective (fun i => L r i j))) ∧
    (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ →
      Function.Injective (fun p : Fin 10 × Fin 10 => (L r₁ p.1 p.2, L r₂ p.1 p.2)))

-- The tables come from eleven translation orbits in Z/9Z and one all-infinity cell.
-- The inverse table certifies that the two output symbols uniquely determine a cell.
private def squareA : List (Fin 10) := [
   8, 2, 5, 7, 0, 9, 6, 4, 1, 3,
   2, 0, 3, 6, 8, 1, 9, 7, 5, 4,
   6, 3, 1, 4, 7, 0, 2, 9, 8, 5,
   0, 7, 4, 2, 5, 8, 1, 3, 9, 6,
   9, 1, 8, 5, 3, 6, 0, 2, 4, 7,
   5, 9, 2, 0, 6, 4, 7, 1, 3, 8,
   4, 6, 9, 3, 1, 7, 5, 8, 2, 0,
   3, 5, 7, 9, 4, 2, 8, 6, 0, 1,
   1, 4, 6, 8, 9, 5, 3, 0, 7, 2,
   7, 8, 0, 1, 2, 3, 4, 5, 6, 9]
private def squareB : List (Fin 10) := [
   1, 6, 4, 7, 3, 2, 9, 5, 8, 0,
   0, 2, 7, 5, 8, 4, 3, 9, 6, 1,
   7, 1, 3, 8, 6, 0, 5, 4, 9, 2,
   9, 8, 2, 4, 0, 7, 1, 6, 5, 3,
   6, 9, 0, 3, 5, 1, 8, 2, 7, 4,
   8, 7, 9, 1, 4, 6, 2, 0, 3, 5,
   4, 0, 8, 9, 2, 5, 7, 3, 1, 6,
   2, 5, 1, 0, 9, 3, 6, 8, 4, 7,
   5, 3, 6, 2, 1, 9, 4, 7, 0, 8,
   3, 4, 5, 6, 7, 8, 0, 1, 2, 9]
private def inversePair : List ℕ := [
   25, 53, 11, 4, 78, 92, 69, 87, 46, 30,
   57, 36, 64, 22, 15, 80, 93, 79, 8, 41,
   10, 68, 47, 75, 33, 26, 1, 94, 89, 52,
   9, 21, 70, 58, 86, 44, 37, 12, 95, 63,
   96, 19, 32, 81, 60, 7, 55, 48, 23, 74,
   34, 97, 29, 43, 2, 71, 18, 66, 50, 85,
   61, 45, 98, 39, 54, 13, 82, 20, 77, 6,
   88, 72, 56, 90, 49, 65, 24, 3, 31, 17,
   42, 0, 83, 67, 91, 59, 76, 35, 14, 28,
   73, 84, 5, 16, 27, 38, 40, 51, 62, 99]

private def L (r : Fin 2) (i j : Fin 10) : Fin 10 :=
  (if r = 0 then squareA else squareB).getD (10*i.val+j.val) 0

private theorem row_inj : ∀ (r : Fin 2) (i : Fin 10), Function.Injective (L r i) := by
  unfold Function.Injective
  decide +kernel

private theorem col_inj : ∀ (r : Fin 2) (j : Fin 10), Function.Injective (fun i => L r i j) := by
  unfold Function.Injective
  decide +kernel

private def code (p : Fin 10 × Fin 10) : ℕ := 10*p.1.val+p.2.val

private theorem inverse_ok : ∀ p : Fin 10 × Fin 10,
    inversePair.getD (10*(L 0 p.1 p.2).val+(L 1 p.1 p.2).val) 100 = code p := by decide +kernel

private theorem code_inj : Function.Injective code := by
  intro p q h
  apply Prod.ext <;> apply Fin.ext
  · have hp := p.2.isLt
    have hq := q.2.isLt
    simp only [code] at h
    omega
  · have hp := p.2.isLt
    have hq := q.2.isLt
    simp only [code] at h
    omega

private theorem orthog01 : Function.Injective (fun p : Fin 10 × Fin 10 =>
    (L 0 p.1 p.2,L 1 p.1 p.2)) := by
  intro p q h
  apply code_inj
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change L 0 p.1 p.2 = L 0 q.1 q.2 at h₁
  change L 1 p.1 p.2 = L 1 q.1 q.2 at h₂
  rw [← inverse_ok p, ← inverse_ok q, h₁, h₂]

theorem target_bound : MolsOrder10MaxKnownCountBound 2 := by
  refine ⟨2,L,by norm_num,?_ ,?_⟩
  · intro r
    exact ⟨fun i => (Fintype.bijective_iff_injective_and_card _).2 ⟨row_inj r i,rfl⟩,
      fun j => (Fintype.bijective_iff_injective_and_card _).2 ⟨col_inj r j,rfl⟩⟩
  · intro r s h
    fin_cases r <;> fin_cases s
    · exact (h rfl).elim
    · exact orthog01
    · intro p q he
      exact orthog01 (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
    · exact (h rfl).elim

#print axioms target_bound

end SharpBounds

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ra/b48-ramsey-r-3-5-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for `R(3, 5) ≥ C`:
    there exists a symmetric 2-coloring of the complete graph on `N` vertices (`C ≤ N + 1`)
    with no monochromatic `K_3` (color `true`) and no monochromatic `K_5` (color `false`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (N : ℕ) (c : Fin N → Fin N → Bool),
    C ≤ (N : ℝ) + 1 ∧
    (∀ i j : Fin N, c i j = c j i) ∧
    (¬ ∃ S : Finset (Fin N), S.card = 3 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y = true) ∧
    (¬ ∃ T : Finset (Fin N), T.card = 5 ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x y = false)

theorem target_bound : target_pred (14) := by
  unfold target_pred
  let masks : Fin 13 → ℕ := ![4386, 581, 1162, 2324, 4648, 1105, 2210, 4420, 649, 1298, 2596, 5192, 2193]
  let adj (i j : Fin 13) := (masks i).testBit j.val
  have red (x0 : Fin 13) :
      ∀ (x1 : Fin 13), x0 < x1 → adj x0 x1 = true → ∀ (x2 : Fin 13), x1 < x2 → adj x0 x2 = true → adj x1 x2 = true → False := by
    fin_cases x0 <;> decide
  have blue (x0 : Fin 13) :
      ∀ (x1 : Fin 13), x0 < x1 → adj x0 x1 = false → ∀ (x2 : Fin 13), x1 < x2 → adj x0 x2 = false → adj x1 x2 = false → ∀ (x3 : Fin 13), x2 < x3 → adj x0 x3 = false → adj x1 x3 = false → adj x2 x3 = false → ∀ (x4 : Fin 13), x3 < x4 → adj x0 x4 = false → adj x1 x4 = false → adj x2 x4 = false → adj x3 x4 = false → False := by
    fin_cases x0 <;> decide
  refine ⟨13, adj, by norm_num, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  ·
    rintro ⟨S,hS,hm⟩
    let e := S.orderEmbOfFin hS
    exact red (e 0) (e 1) (e.strictMono (by decide : (0 : Fin 3) < 1)) (hm _ (S.orderEmbOfFin_mem hS 0) _ (S.orderEmbOfFin_mem hS 1) (e.strictMono (by decide : (0 : Fin 3) < 1)).ne) (e 2) (e.strictMono (by decide : (1 : Fin 3) < 2)) (hm _ (S.orderEmbOfFin_mem hS 0) _ (S.orderEmbOfFin_mem hS 2) (e.strictMono (by decide : (0 : Fin 3) < 2)).ne) (hm _ (S.orderEmbOfFin_mem hS 1) _ (S.orderEmbOfFin_mem hS 2) (e.strictMono (by decide : (1 : Fin 3) < 2)).ne)
  ·
    rintro ⟨S,hS,hm⟩
    let e := S.orderEmbOfFin hS
    exact blue (e 0) (e 1) (e.strictMono (by decide : (0 : Fin 5) < 1)) (hm _ (S.orderEmbOfFin_mem hS 0) _ (S.orderEmbOfFin_mem hS 1) (e.strictMono (by decide : (0 : Fin 5) < 1)).ne) (e 2) (e.strictMono (by decide : (1 : Fin 5) < 2)) (hm _ (S.orderEmbOfFin_mem hS 0) _ (S.orderEmbOfFin_mem hS 2) (e.strictMono (by decide : (0 : Fin 5) < 2)).ne) (hm _ (S.orderEmbOfFin_mem hS 1) _ (S.orderEmbOfFin_mem hS 2) (e.strictMono (by decide : (1 : Fin 5) < 2)).ne) (e 3) (e.strictMono (by decide : (2 : Fin 5) < 3)) (hm _ (S.orderEmbOfFin_mem hS 0) _ (S.orderEmbOfFin_mem hS 3) (e.strictMono (by decide : (0 : Fin 5) < 3)).ne) (hm _ (S.orderEmbOfFin_mem hS 1) _ (S.orderEmbOfFin_mem hS 3) (e.strictMono (by decide : (1 : Fin 5) < 3)).ne) (hm _ (S.orderEmbOfFin_mem hS 2) _ (S.orderEmbOfFin_mem hS 3) (e.strictMono (by decide : (2 : Fin 5) < 3)).ne) (e 4) (e.strictMono (by decide : (3 : Fin 5) < 4)) (hm _ (S.orderEmbOfFin_mem hS 0) _ (S.orderEmbOfFin_mem hS 4) (e.strictMono (by decide : (0 : Fin 5) < 4)).ne) (hm _ (S.orderEmbOfFin_mem hS 1) _ (S.orderEmbOfFin_mem hS 4) (e.strictMono (by decide : (1 : Fin 5) < 4)).ne) (hm _ (S.orderEmbOfFin_mem hS 2) _ (S.orderEmbOfFin_mem hS 4) (e.strictMono (by decide : (2 : Fin 5) < 4)).ne) (hm _ (S.orderEmbOfFin_mem hS 3) _ (S.orderEmbOfFin_mem hS 4) (e.strictMono (by decide : (3 : Fin 5) < 4)).ne)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

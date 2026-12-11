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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ra/b48-ramsey-r-3-3-3-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for 3-color Ramsey number `R(3, 3, 3) ≥ C`:
    existence of a symmetric 3-coloring of `K_N` (`C ≤ N + 1`) with no monochromatic triangle. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (N : ℕ) (c : Fin N → Fin N → Fin 3),
    C ≤ (N : ℝ) + 1 ∧
    (∀ i j : Fin N, c i j = c j i) ∧
    (∀ col : Fin 3, ¬ ∃ S : Finset (Fin N), S.card = 3 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y = col)

theorem target_bound : target_pred (17) := by
  unfold target_pred
  let cs : Fin 16 → Fin 3 := ![0, 0, 0, 1, 0, 1, 2, 1, 0, 2, 1, 1, 2, 2, 2, 0]
  let adj (i j : Fin 16) := cs ⟨(i.val ^^^ j.val) % 16, Nat.mod_lt _ (by decide)⟩
  have check (col : Fin 3) (x0 : Fin 16) :
      ∀ (x1 : Fin 16), x0 < x1 → adj x0 x1 = col → ∀ (x2 : Fin 16), x1 < x2 → adj x0 x2 = col → adj x1 x2 = col → False := by
    fin_cases col <;> fin_cases x0 <;> decide
  refine ⟨16, adj, by norm_num, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro col
    rintro ⟨S,hS,hm⟩
    let e := S.orderEmbOfFin hS
    exact check col (e 0) (e 1) (e.strictMono (by decide : (0 : Fin 3) < 1)) (hm _ (S.orderEmbOfFin_mem hS 0) _ (S.orderEmbOfFin_mem hS 1) (e.strictMono (by decide : (0 : Fin 3) < 1)).ne) (e 2) (e.strictMono (by decide : (1 : Fin 3) < 2)) (hm _ (S.orderEmbOfFin_mem hS 0) _ (S.orderEmbOfFin_mem hS 2) (e.strictMono (by decide : (0 : Fin 3) < 2)).ne) (hm _ (S.orderEmbOfFin_mem hS 1) _ (S.orderEmbOfFin_mem hS 2) (e.strictMono (by decide : (1 : Fin 3) < 2)).ne)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

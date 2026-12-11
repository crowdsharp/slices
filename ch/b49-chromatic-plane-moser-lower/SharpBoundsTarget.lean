/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b49-chromatic-plane-moser-lower/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Hadwiger–Nelson lower bound `χ(ℝ²) ≥ C`:
    there exists a finite point set `P : Fin n → ℝ × ℝ` such that every `k`-coloring with `k < C`
    contains two points at Euclidean distance `1` of the same color. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (n : ℕ) (P : Fin n → ℝ × ℝ),
    ∀ (k : ℕ), (k : ℝ) < C →
      ∀ col : Fin n → Fin k,
        ∃ i j : Fin n,
          ((P i).1 - (P j).1) ^ 2 + ((P i).2 - (P j).2) ^ 2 = 1 ∧ col i = col j

private theorem rhombus_colors (a b c d : Fin 3) :
    a ≠ b → a ≠ c → b ≠ c → b ≠ d → c ≠ d → a = d := by
  decide +revert

private theorem spindle_colors (col : Fin 7 → Fin 3) :
    col 0 ≠ col 1 → col 0 ≠ col 2 → col 1 ≠ col 2 →
    col 1 ≠ col 3 → col 2 ≠ col 3 →
    col 0 ≠ col 4 → col 0 ≠ col 5 → col 4 ≠ col 5 →
    col 4 ≠ col 6 → col 5 ≠ col 6 → col 3 ≠ col 6 → False := by
  intro h01 h02 h12 h13 h23 h04 h05 h45 h46 h56 h36
  exact h36 ((rhombus_colors _ _ _ _ h01 h02 h12 h13 h23).symm.trans
    (rhombus_colors _ _ _ _ h04 h05 h45 h46 h56))

theorem target_bound : target_pred 4 := by
  let r := Real.sqrt 3
  let s := Real.sqrt 11 / 6
  let R : ℝ × ℝ → ℝ × ℝ := fun p => ((5/6)*p.1 - s*p.2, s*p.1 + (5/6)*p.2)
  let P : Fin 7 → ℝ × ℝ :=
    ![(0,0), (r/2,1/2), (r/2,-1/2), (r,0), R (r/2,1/2), R (r/2,-1/2), R (r,0)]
  let D (i j : Fin 7) : ℝ :=
    ((P i).1-(P j).1)^2 + ((P i).2-(P j).2)^2
  have hr : r^2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : s^2 = 11/36 := by
    dsimp [s]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hscale : r^2*s^2 = 11/12 := by rw [hr, hs]; norm_num
  have h01 : D 0 1 = 1 := by
    dsimp [D, P, R]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]
    nlinarith only [hr, hs, hscale]
  have h02 : D 0 2 = 1 := by
    dsimp [D, P, R]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]
    nlinarith only [hr, hs, hscale]
  have h12 : D 1 2 = 1 := by
    dsimp [D, P, R]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]
  have h13 : D 1 3 = 1 := by
    dsimp [D, P, R]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]
    nlinarith only [hr, hs, hscale]
  have h23 : D 2 3 = 1 := by
    dsimp [D, P, R]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]
    nlinarith only [hr, hs, hscale]
  have h04 : D 0 4 = 1 := by
    dsimp [D, P, R]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]
    nlinarith only [hr, hs, hscale]
  have h05 : D 0 5 = 1 := by
    dsimp [D, P, R]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]
    nlinarith only [hr, hs, hscale]
  have h45 : D 4 5 = 1 := by
    dsimp [D, P, R]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]
    nlinarith only [hr, hs, hscale]
  have h46 : D 4 6 = 1 := by
    dsimp [D, P, R]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]
    nlinarith only [hr, hs, hscale]
  have h56 : D 5 6 = 1 := by
    dsimp [D, P, R]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]
    nlinarith only [hr, hs, hscale]
  have h36 : D 3 6 = 1 := by
    dsimp [D, P, R]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]
    nlinarith only [hr, hs, hscale]
  refine ⟨7, P, ?_⟩
  intro k hk col
  have hki : k ≤ 3 := by
    have hlt : k < 4 := by exact_mod_cast hk
    omega
  by_contra! h
  let col3 (i : Fin 7) : Fin 3 := ⟨(col i).val, (col i).isLt.trans_le hki⟩
  have hh (a b : Fin 7) (hab : D a b = 1) : col3 a ≠ col3 b := by
    intro he
    have he' := congrArg (fun i : Fin 3 => i.val) he
    exact h a b hab (Fin.ext he')
  exact spindle_colors col3 (hh 0 1 h01) (hh 0 2 h02) (hh 1 2 h12) (hh 1 3 h13) (hh 2 3 h23) (hh 0 4 h04) (hh 0 5 h05) (hh 4 5 h45) (hh 4 6 h46) (hh 5 6 h56) (hh 3 6 h36)

#print axioms target_bound

end SharpBounds

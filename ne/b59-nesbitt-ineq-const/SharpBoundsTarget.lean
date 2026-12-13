import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

namespace Nesbitt349

theorem titu (a b c x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (a + b + c)^2 / (x+y+z) ≤ a^2/x + b^2/y + c^2/z := by
  let g : Fin 3 → ℝ := ![x,y,z]
  have hp (i : Fin 3) (_ : i ∈ Finset.univ) : 0 < g i := by
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  simpa only [g, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using Finset.sq_sum_div_le_sum_sq_div Finset.univ ![a,b,c] hp


end Nesbitt349

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ne/b59-nesbitt-ineq-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Nesbitt's Inequality (1903):
    for all `a, b, c > 0`, `C ≤ a/(b+c) + b/(c+a) + c/(a+b)` (exact `C = 3/2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    C ≤ a / (b + c) + b / (c + a) + c / (a + b)

theorem target_bound : target_pred (3/2) := by
  intro a b c ha hb hc
  have hx : 0 < b+c := by linarith
  have hy : 0 < c+a := by linarith
  have hz : 0 < a+b := by linarith
  let S := a+b+c
  have hS : 0 < S := by dsimp [S]; linarith
  have h := Nesbitt349.titu 1 1 1 (b+c) (c+a) (a+b) hx hy hz
  simp only [one_pow] at h
  have hden : (b+c)+(c+a)+(a+b) = 2*S := by dsimp [S]; ring
  rw [hden] at h
  have hmul := (div_le_iff₀ (show 0 < 2*S by positivity)).mp h
  have hA : S * (1/(b+c)) = a/(b+c) + 1 := by dsimp [S]; field_simp; ring
  have hB : S * (1/(c+a)) = b/(c+a) + 1 := by dsimp [S]; field_simp; ring
  have hC : S * (1/(a+b)) = c/(a+b) + 1 := by dsimp [S]; field_simp; ring
  rw [mul_comm _ (2*S), mul_assoc] at hmul
  simp only [mul_add, hA, hB, hC] at hmul
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

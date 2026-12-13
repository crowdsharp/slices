import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under sh/b59-shapiro-cyclic-n4/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Shapiro's Cyclic Inequality (`n = 4`):
    for all `a, b, c, d > 0`, `C ≤ a/(b+c) + b/(c+d) + c/(d+a) + d/(a+b)` (exact `C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d →
    C ≤ a / (b + c) + b / (c + d) + c / (d + a) + d / (a + b)

theorem target_bound : target_pred (2) := by
  intro a b c d ha hb hc hd
  let g : Fin 4 → ℝ := ![a*(b+c),b*(c+d),c*(d+a),d*(a+b)]
  have hp (i : Fin 4) (_ : i ∈ Finset.univ) : 0 < g i := by
    fin_cases i
    · change 0 < a*(b+c); positivity
    · change 0 < b*(c+d); positivity
    · change 0 < c*(d+a); positivity
    · change 0 < d*(a+b); positivity
  have h := Finset.sq_sum_div_le_sum_sq_div Finset.univ ![a,b,c,d] hp
  simp only [g, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
  have hA : a^2/(a*(b+c)) = a/(b+c) := by field_simp
  have hB : b^2/(b*(c+d)) = b/(c+d) := by field_simp
  have hC : c^2/(c*(d+a)) = c/(d+a) := by field_simp
  have hD : d^2/(d*(a+b)) = d/(a+b) := by field_simp
  rw [hA, hB, hC, hD] at h
  refine le_trans ?_ h
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg (a-c), sq_nonneg (b-d)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

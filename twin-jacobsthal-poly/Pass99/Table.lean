import Mathlib.Data.Rat.Cast.Order

namespace Subcubic.Pass99

/-- Rational data for the 480 quotient bins of one window. The potential pays
for the main sum and the variation charge simultaneously. -/
structure Table where
  a : ℚ
  step : ℚ
  k : ℚ
  den : ℕ → ℚ
  w : ℕ → ℚ
  pot : ℕ → ℚ

def Table.b (t : Table) (j : ℕ) : ℚ := t.a+j*t.step

def CellOK (t : Table) (j : ℕ) : Prop :=
  0 < t.den j ∧ 0 ≤ t.w j ∧
  (1+1/10^14)*(1-t.k*t.b j) ≤ 2*t.w j*t.den j ∧
  t.w j*(t.step/t.b j) + (7/50000)*|t.w j-t.w (j+1)| ≤ t.pot (j+1)-t.pot j

instance (t : Table) (j : ℕ) : Decidable (CellOK t j) := by unfold CellOK; infer_instance

structure Certified (t : Table) (u : ℚ) : Prop where
  a_pos : 0 < t.a
  step_pos : 0 < t.step
  k_pos : 0 < t.k
  last : t.b 480 = 1/t.k
  zero : t.w 480 = 0
  cells : ∀ j : Fin 480, CellOK t j
  budget : t.pot 480-t.pot 0 + (7/50000)*t.w 0 ≤ u

end Subcubic.Pass99

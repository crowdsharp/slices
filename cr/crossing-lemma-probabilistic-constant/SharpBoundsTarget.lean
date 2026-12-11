import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Probabilistic Crossing Number Lemma Constant (cr(G) ≥ C · e³ / n², C = 1/64) (`crossing-lemma-probabilistic-constant`):
    Exact leading constant 1/64 obtained from the random-subgraph Euler inequality p^4 cr ≥ p^2 e − 3pn. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n e cr : ℝ), 0 < n → 4 * n ≤ e →
    (∀ p : ℝ, 0 < p → p ≤ 1 → p ^ 2 * e - 3 * p * n ≤ p ^ 4 * cr) →
    C * (e ^ 3 / n ^ 2) ≤ cr

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1 / 64) := by
  refine ⟨by norm_num, ?_⟩
  intro n e cr hn he h
  have ep : 0 < e := by linarith
  have en := ep.ne'
  have nn := hn.ne'
  let p := 4*n/e
  have pp : 0 < p := by dsimp [p]; positivity
  have pe : p ≤ 1 := (div_le_one ep).2 he
  calc
    _ = (p^2*e-3*p*n)/p^4 := by dsimp [p]; field_simp [en,nn] <;> ring
    _ ≤ cr := (div_le_iff₀ (by positivity)).2 (by simpa only [mul_comm] using h p pp pe)
end SharpBounds

#print axioms SharpBounds.target_bound

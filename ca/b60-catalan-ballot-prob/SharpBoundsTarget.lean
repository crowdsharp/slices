import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Ballot theorem identity: `((p+q).choose p - 2*(p+q-1).choose p) / (p+q).choose p ≥ C * (p - q)/(p + q)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p q : ℕ, q < p →
    C * (((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ))) ≤
      (((Nat.choose (p + q) p : ℝ) - 2 * (Nat.choose (p + q - 1) p : ℝ)) / (Nat.choose (p + q) p : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1 : ℝ) := by
  intro p q hp
  have hn : 0 < p + q := by omega
  have hN : (0 : ℝ) < (p:ℝ)+q := by exact_mod_cast hn
  have hC : 0 < (Nat.choose (p+q) p : ℝ) :=
    by exact_mod_cast Nat.choose_pos (show p ≤ p+q by omega)
  have hchoose := Nat.choose_mul_succ_eq (p+q-1) p
  rw [show p+q-1+1=p+q by omega, show p+q-p=q by omega] at hchoose
  have hreal : (Nat.choose (p+q-1) p : ℝ) * ((p:ℝ)+q) =
      (Nat.choose (p+q) p : ℝ) * (q:ℝ) := by exact_mod_cast hchoose
  simp only [one_mul]
  apply (div_le_div_iff₀ hN hC).2
  nlinarith only [hreal]

end SharpBounds

#print axioms SharpBounds.target_bound

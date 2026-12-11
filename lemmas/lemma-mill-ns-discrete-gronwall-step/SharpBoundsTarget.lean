import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Discrete Grönwall Step for Local-in-Time Enstrophy Control
CrowdSharp Structural Lemma `lemma-mill-ns-discrete-gronwall-step` (Millennium Buildup — `summit-millennium-navier-stokes-3d`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-mill-ns-discrete-gronwall-step`. -/
def mill_ns_discrete_gronwall_step : Prop :=
  ∀ (r : ℝ) (y : ℕ → ℝ), 0 ≤ r → (∀ k, y (k + 1) ≤ (1 + r) * y k) →
    ∀ n, y n ≤ (1 + r) ^ n * y 0

theorem target_lemma : mill_ns_discrete_gronwall_step := by
  intro r y hr h n
  have hpos : 0 ≤ 1 + r := add_nonneg zero_le_one hr
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ (1 + r) * y n := h n
      _ ≤ (1 + r) * ((1 + r) ^ n * y 0) := mul_le_mul_of_nonneg_left ih hpos
      _ = _ := by rw [pow_succ, mul_comm ((1 + r) ^ n) (1 + r), mul_assoc]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

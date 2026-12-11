import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Lovász condition geometric decay: if ‖b*_{i+1}‖² ≥ (1/2) ‖b*_i‖² for all i, then ‖b*_0‖² ≤ 2^i ‖b*_i‖². -/
def lll_lovasz_decay_spec : Prop :=
  ∀ (n : ℕ) (g : ℕ → ℝ),
    (∀ i, 0 < g i) →
    (∀ i, i + 1 < n → (1 / 2 : ℝ) * g i ≤ g (i + 1)) →
    ∀ i, i < n → g 0 ≤ (2 : ℝ) ^ i * g i

theorem target_lemma : lll_lovasz_decay_spec := by
  intro n g _ h i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hi' : i < n := by omega
    have hg : g i ≤ 2 * g (i+1) := by linarith [h i hi]
    calc
      g 0 ≤ 2^i * g i := ih hi'
      _ ≤ 2^i * (2 * g (i+1)) :=
        mul_le_mul_of_nonneg_left hg (pow_nonneg (by norm_num) _)
      _ = 2^(i+1) * g (i+1) := by rw [pow_succ,mul_assoc]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

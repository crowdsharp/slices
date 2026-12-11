import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Fourth-Power Binomial Log₁₆ Rate log₁₆(b_21)/21 (n = 21). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log ((∑ k ∈ Finset.range (21 + 1), (Nat.choose 21 k) ^ 4 : ℕ) : ℝ) / (21 * Real.log 16)

end SharpBounds

namespace SharpBounds
private theorem logRate {a n p q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (bound : (16 : ℕ)^(n*p) ≤ a^q) :
    (p:ℝ)/q ≤ Real.log a / (n * Real.log 16) := by
  have hr : (16:ℝ)^(n*p) ≤ (a:ℝ)^q := by exact_mod_cast bound
  have h := Real.log_le_log (by positivity) hr
  rw [Real.log_pow, Real.log_pow, Nat.cast_mul] at h
  apply (div_le_div_iff₀ (by exact_mod_cast hq) (mul_pos (by exact_mod_cast hn) (Real.log_pos (by norm_num)))).2
  nlinarith only [h]

theorem target_bound : target_pred (885/986) := by
  unfold target_pred
  rw [show (∑ k ∈ Finset.range (21+1), (Nat.choose 21 k)^4 : ℕ) = 49695724681594007254920 by decide]
  exact logRate (a:=49695724681594007254920) (n:=21) (p:=885) (q:=986) (by decide) (by decide) (by decide +kernel)
end SharpBounds

#print axioms SharpBounds.target_bound

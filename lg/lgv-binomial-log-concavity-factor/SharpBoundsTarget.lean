import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Universal Pascal Binomial Log-Concavity Ratio (C(n, k)² ≥ C · C(n, k−1) C(n, k+1), C = 1) (`lgv-binomial-log-concavity-factor`):
    Exact sharp universal constant C = 1 in C(n, k)^2 >= C * C(n, k-1) * C(n, k+1). -/
def LgvBinomialLogConcavityFactorBound (C : ℝ) : Prop :=
  ∀ (n k : ℕ), 1 ≤ k → k < n →
    C * ((Nat.choose n (k - 1) : ℝ) * (Nat.choose n (k + 1) : ℝ)) ≤ ((Nat.choose n k : ℝ) ^ 2)

end SharpBounds

namespace SharpBounds
private theorem strict_row : ∀ n k : ℕ, 1 ≤ k → k < n → n.choose (k-1) * n.choose (k+1) < (n.choose k)^2 := by
  intro n k hlo hup
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_sub_one]
  have h₀ := Nat.choose_succ_right_eq n k
  have h₁ := Nat.choose_succ_right_eq n (k+1)
  let a := n.choose k
  let b := n.choose (k+1)
  let c := n.choose (k+1+1)
  let t := n-(k+1)
  have hA : a * (t+1) = b*(k+1) := by
    have e : t+1=n-k := by dsimp [t]; omega
    simpa only [e,a,b] using h₀.symm
  have hC : c*(k+2) = b*t := h₁
  have hb : 0 < b := Nat.choose_pos (by omega)
  have e : a*c*((t+1)*(k+2)) = b^2*((k+1)*t) := calc
    _ = (a*(t+1))*(c*(k+2)) := by ring
    _ = _ := by rw [hA,hC]; ring
  have hscale : (k+1)*t < (t+1)*(k+2) := by nlinarith
  have hh := Nat.mul_lt_mul_of_pos_left hscale (pow_pos hb 2)
  change a*c < b^2
  exact Nat.lt_of_mul_lt_mul_right (e.symm ▸ hh)
theorem target_bound : LgvBinomialLogConcavityFactorBound (1) := by
  intro n k hlo hup
  rw [one_mul]
  exact_mod_cast (strict_row n k hlo hup).le
end SharpBounds

#print axioms SharpBounds.target_bound

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Heron–Rota–Welsh Matroid Log-Concavity Ratio Floor (w_k² / (w_{k−1} w_{k+1}) ≥ C = 1) (`hrw-matroid-log-concavity-floor`):
    Sharp universal log-concavity constant C = 1 for the Whitney numbers of the first kind of every matroid. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n k : ℕ), 1 ≤ k → k < n →
    C * ((Nat.choose n (k - 1) : ℝ) * (Nat.choose n (k + 1) : ℝ)) ≤ ((Nat.choose n k : ℝ) ^ 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  have hb (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
      Nat.choose n (k-1)*Nat.choose n (k+1) ≤ Nat.choose n k ^ 2 := by
    have first := Nat.choose_succ_right_eq n (k-1)
    rw [show k-1+1=k by omega,show n-(k-1)=n+1-k by omega] at first
    have next := Nat.choose_succ_right_eq n k
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos (by omega : 0<k+1) (by omega : 0<n+1-k))
    calc
      _ = (Nat.choose n (k-1)*(n+1-k))*(Nat.choose n (k+1)*(k+1)) := by ring
      _ = (k*(n-k)) * Nat.choose n k^2 := by rw [← first,next]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  refine ⟨zero_lt_one, ?_⟩
  intro n k hk hkn
  rw [one_mul]
  exact_mod_cast hb n k hk hkn
end SharpBounds

#print axioms SharpBounds.target_bound

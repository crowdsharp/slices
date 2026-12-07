import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

namespace SharpBounds

/-- 2-Adic Valuation Constraint on m − 1 and m + 1 for Solutions to n! + 1 = m² (n ≥ 8): max(v₂(m−1), v₂(m+1)) ≥ v₂(n!) − C (`For n >= 4 and m >= 2 with n! + 1 = m^2, max(padicValNat 2 (m-1), padicValNat 2 (m+1)) >= padicValNat 2 (n!) - C  (C = 1)`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n m : ℕ), 4 ≤ n → 2 ≤ m → Nat.factorial n + 1 = m ^ 2 → (padicValNat 2 (Nat.factorial n) : ℝ) - C ≤ (max (padicValNat 2 (m - 1)) (padicValNat 2 (m + 1)) : ℝ)

end SharpBounds
namespace SharpBounds
theorem target_bound : target_pred 1 := by
  refine ⟨by norm_num, ?_⟩
  intro n m _ hm he
  have ha : m-1 ≠ 0 := by omega
  have hb : m+1 ≠ 0 := by omega
  have hfac : n.factorial = (m-1)*(m+1) := by
    have h : m-1+1 = m := by omega
    nlinarith [h,congrArg (fun u : ℕ => u * (m+1)) h]
  have small : multiplicity 2 (m-1) ≤ 1 ∨ multiplicity 2 (m+1) ≤ 1 := by
    by_contra! h
    have h1 := (multiplicity_dvd_iff_le (p:=2) (n:=2) ha).mpr (by omega : 2 ≤ multiplicity 2 (m-1))
    have h2 := (multiplicity_dvd_iff_le (p:=2) (n:=2) hb).mpr (by omega : 2 ≤ multiplicity 2 (m+1))
    norm_num at h1 h2
    omega
  simp only [Nat.padicValNat_def, hfac, Nat.multiplicity_mul (p:=2) ha hb, Nat.cast_add]
  rcases small with h|h
  · have x : ((multiplicity 2 (m-1)) : ℝ) ≤ 1 := by exact_mod_cast h
    push_cast
    exact le_trans (by linarith) (le_max_right _ _)
  · have x : ((multiplicity 2 (m+1)) : ℝ) ≤ 1 := by exact_mod_cast h
    push_cast
    exact le_trans (by linarith) (le_max_left _ _)
end SharpBounds
#print axioms SharpBounds.target_bound

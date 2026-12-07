import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
noncomputable local instance (n : ℕ) : Decidable (∃ m ∈ Finset.Icc 1 (n.factorial+1), n.factorial+1 = m^2) := Classical.propDecidable _

namespace SharpBounds

/-- Exact Count of Brocard–Ramanujan Brown Number Pairs (n, m) With n! + 1 = m² for 1 ≤ n ≤ 20 (`#{1 <= n <= 20 : exists m, n! + 1 = m^2} = C = 3  (4!+1=25, 5!+1=121, 7!+1=5041=71^2)`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 1 20).filter (fun n => ∃ m ∈ Finset.Icc 1 (Nat.factorial n + 1), Nat.factorial n + 1 = m ^ 2)).card : ℝ) = C

end SharpBounds
namespace SharpBounds
private theorem square_test (a : ℕ) (ha : 1 ≤ a) :
    (∃ m ∈ Finset.Icc 1 a, a = m ^ 2) ↔ a = a.sqrt ^ 2 := by
  constructor
  · rintro ⟨m,hm,rfl⟩
    rw [Nat.sqrt_eq']
  · intro h
    refine ⟨a.sqrt,Finset.mem_Icc.mpr ⟨?_,Nat.sqrt_le_self _⟩,h⟩
    by_contra! hh
    have hz : a.sqrt = 0 := by omega
    simp [hz] at h
    omega
theorem target_bound : target_pred 3 := by
  unfold target_pred
  let good := (Finset.Icc 1 20).filter (fun n => n.factorial+1 = (n.factorial+1).sqrt ^ 2)
  trans (good.card : ℝ)
  · congr 2
    ext n
    simp only [good,Finset.mem_filter]
    exact and_congr_right (fun _ => square_test _ (by omega))
  exact_mod_cast (show ((Finset.Icc 1 20).filter (fun n => n.factorial+1 = (n.factorial+1).sqrt ^ 2)).card = 3 by decide +kernel)
end SharpBounds
#print axioms SharpBounds.target_bound

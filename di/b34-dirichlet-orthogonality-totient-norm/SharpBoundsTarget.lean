import Mathlib.Data.Nat.Totient
import Mathlib.Basic.Real.Basic

open Classical

namespace SharpBounds

/-- Dirichlet Character Orthogonality Normalization Constant ∑_{a coprime q} 1 / φ(q) = C (`#{1 <= a <= q : gcd(a, q) = 1} = C * phi(q)  for all q >= 1  (exact C = 1)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → (((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card : ℝ) = C * (Nat.totient q : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  intro q hq
  rw [one_mul]
  exact_mod_cast (show ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card=q.totient by
    have he : Finset.Ico 1 (1+q) = Finset.Icc 1 q := by ext; simp; omega
    simpa [he,Nat.coprime_comm] using Nat.filter_coprime_Ico_eq_totient q 1)
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

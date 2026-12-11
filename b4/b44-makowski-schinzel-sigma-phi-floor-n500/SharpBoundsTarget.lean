import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace SharpBounds

/-- Makowski–Schinzel Iterated Divisor–Totient Floor min_{1≤n≤500} σ(φ(n)) / n ≥ C (Exact 1 / 2) (`min_{1 <= n <= 500} sigma(phi(n)) / n >= C  (2/5 -> sharp 1/2)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n ∈ Finset.Icc 1 500, C ≤ (((Nat.divisors (Nat.totient n)).sum id : ℕ) : ℝ) / (n : ℝ)

end SharpBounds

namespace SharpBounds
private def fastPhi (n : ℕ) := (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p-1)
private theorem cert : ∀ i : Fin 501, i.val ≤ 2*((fastPhi i.val).divisors.sum id) := by decide +kernel
theorem target_bound : target_pred (1/2) := by
  intro n hn
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
  have h := cert ⟨n,by omega⟩
  change n ≤ 2*((fastPhi n).divisors.sum id) at h
  have ht : fastPhi n = n.totient := (Nat.totient_eq_div_primeFactors_mul n).symm
  rw [ht] at h
  have hreal : (n:ℝ) ≤ 2*(((n.totient.divisors.sum id):ℕ):ℝ) := by exact_mod_cast h
  apply (le_div_iff₀ (show (0:ℝ)<n by exact_mod_cast (show 0<n by omega))).mpr
  linarith
end SharpBounds
#print axioms SharpBounds.target_bound

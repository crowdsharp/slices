import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic
namespace SharpBounds

/-- Airtight Mathlib-bound spec: every composite `n` satisfying Lehmer's totient condition
    `φ(n) ∣ n - 1` is odd and squarefree (`C = 1` max prime-power exponent). -/
def B22LehmerTotientSquarefreeElemBound (C : ℝ) : Prop :=
  C = 1 ∧ ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → Nat.totient n ∣ (n - 1) → Odd n ∧ Squarefree n

end SharpBounds

namespace SharpBounds
private theorem coprime_predecessor {n p : ℕ} (hn : 2≤n) (hp : p∈n.primeFactors)
    (hd : n.totient ∣ n-1) : ¬ p ∣ n.totient := by
  intro h
  have w := Nat.dvd_sub (Nat.dvd_of_mem_primeFactors hp) (h.trans hd)
  rw [show n-(n-1)=1 by omega] at w
  exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one w

private theorem squarefree_lehmer {n:ℕ} (hn: 2≤n) (hd:n.totient ∣ n-1) : Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hh
  have dvdn : p ∣ n := (dvd_mul_right p p).trans hh
  have mem := Nat.mem_primeFactors.mpr ⟨hp,dvdn,by omega⟩
  apply coprime_predecessor hn mem hd
  have t := Nat.totient_dvd_of_dvd hh
  rw [←pow_two,show 2=1+1 by decide,Nat.totient_prime_pow_succ hp,pow_one] at t
  exact (dvd_mul_right p (p-1)).trans t


private theorem four_le {n:ℕ} (hn:2≤n) (np:¬ n.Prime) : 4≤n := by
  by_contra! h
  interval_cases n <;> norm_num at np
theorem target_bound : B22LehmerTotientSquarefreeElemBound (1/1) := by
  refine ⟨by norm_num,?_⟩
  intro n hn np hd
  refine ⟨?_,squarefree_lehmer hn hd⟩
  have hn4 := four_le hn np
  by_contra ev
  have he : 2 ∣ n := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ev)
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he,by omega⟩
  exact coprime_predecessor hn h2 hd (even_iff_two_dvd.mp (Nat.totient_even (by omega)))
end SharpBounds
#print axioms SharpBounds.target_bound

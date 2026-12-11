import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Uniform Matroid (Boolean Lattice) Exact Binomial Log-Concavity (C(n,k)² ≥ C(n,k−1) C(n,k+1)) (`lemma-hrw-binomial-log-concavity`):
    Proves the Heron–Rota–Welsh inequality for every uniform Boolean matroid U_{n,n} via exact factorial ratios. -/
def lemma_hrw_binomial_log_concavity_spec : Prop :=
  ∀ (n k : ℕ), 1 ≤ k → k < n →
    (Nat.choose n (k - 1)) * (Nat.choose n (k + 1)) ≤ (Nat.choose n k) ^ 2

theorem target_lemma : lemma_hrw_binomial_log_concavity_spec := by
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
  exact hb

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_binomial_strict_log_concavity/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Pascal Binomial Strict Log-Concavity (C(n, k − 1) · C(n, k + 1) < C(n, k)² for 1 ≤ k < n) (`lemma-binomial-strict-log-concavity`): Immediate corollary of the 2 × 2 LGV non-intersecting path determinant det[[C(n,k), C(n,k+1)], [C(n,k−1), C(n,k)]] > 0. -/
def lemma_binomial_strict_log_concavity_spec : Prop :=
  ∀ (n k : ℕ), 1 ≤ k → k < n →
    (Nat.choose n (k - 1)) * (Nat.choose n (k + 1)) < (Nat.choose n k) ^ 2

private theorem pascal_strict_log_concavity (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    n.choose (k - 1) * n.choose (k + 1) < (n.choose k) ^ 2 := by
  let a := n.choose (k - 1)
  let b := n.choose k
  let c := n.choose (k + 1)
  let d := n - k
  have h₁ : a * (d + 1) = b * k := by
    simpa only [a, b, d, show k - 1 + 1 = k by omega, show n - (k - 1) = n - k + 1 by omega]
      using (Nat.choose_succ_right_eq n (k - 1)).symm
  have h₂ : c * (k + 1) = b * d := Nat.choose_succ_right_eq n k
  have hmul : (a * c) * ((d + 1) * (k + 1)) = (b ^ 2) * (k * d) := by
    calc
      _ = (a * (d + 1)) * (c * (k + 1)) := by ring
      _ = _ := by rw [h₁, h₂]; ring
  have hb : 0 < b := Nat.choose_pos hkn.le
  have hgap : k * d < (d + 1) * (k + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_comm d k]
    omega
  have hlt : (a * c) * ((d + 1) * (k + 1)) < (b ^ 2) * ((d + 1) * (k + 1)) := by
    rw [hmul]
    exact Nat.mul_lt_mul_of_pos_left hgap (pow_pos hb _)
  exact lt_of_not_ge fun h => hlt.not_ge (Nat.mul_le_mul_right _ h)

theorem target_lemma : lemma_binomial_strict_log_concavity_spec := by
  intro n k hk hkn
  exact pascal_strict_log_concavity n k hk hkn

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

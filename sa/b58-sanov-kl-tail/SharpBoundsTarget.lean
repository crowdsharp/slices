import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sa/b58-sanov-kl-tail/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Sanov / Chernoff Binomial KL Bound:
    for `1 ≤ k < n` and `p ∈ (0, 1)`, `C(n, k) p^k (1-p)^(n-k) ≤ C · (p/(k/n))^k ((1-p)/(1-k/n))^(n-k)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n k : ℕ) (p : ℝ), 1 ≤ k → k < n → 0 < p → p < 1 →
    let q : ℝ := (k : ℝ) / (n : ℝ)
    (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤
      C * (p / q) ^ k * ((1 - p) / (1 - q)) ^ (n - k)

theorem target_bound : target_pred (1) := by
  intro n k p hk hkn hp0 hp1
  let q : ℝ := (k:ℝ)/n
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hkR : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hq0 : 0 < q := div_pos hkR hn
  have hq1 : q < 1 := (div_lt_iff₀ hn).mpr (by simpa only [one_mul] using (show (k:ℝ) < n by exact_mod_cast hkn))
  have hq1' : 0 < 1-q := sub_pos.mpr hq1
  have hbin : (n.choose k:ℝ)*q^k*(1-q)^(n-k) ≤ 1 := by
    have h := Finset.single_le_sum
      (f := fun j : ℕ => q^j*(1-q)^(n-j)*(n.choose j:ℝ))
      (fun j hj => by positivity) (Finset.mem_range.mpr (show k < n+1 by omega))
    rw [← add_pow, add_sub_cancel, one_pow] at h
    linarith only [h]
  change (n.choose k:ℝ)*p^k*(1-p)^(n-k) ≤ 1*(p/q)^k*((1-p)/(1-q))^(n-k)
  rw [one_mul]
  calc
    _ = ((n.choose k:ℝ)*q^k*(1-q)^(n-k))*((p/q)^k*((1-p)/(1-q))^(n-k)) := by
      rw [div_pow p q k,div_pow (1-p) (1-q) (n-k)]
      symm
      calc
        _ = (n.choose k : ℝ)*(q^k*(p^k/q^k))*
            ((1-q)^(n-k)*((1-p)^(n-k)/(1-q)^(n-k))) := by ring
        _ = _ := by rw [mul_div_cancel₀ _ (pow_ne_zero _ hq0.ne'),
          mul_div_cancel₀ _ (pow_ne_zero _ hq1'.ne')]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hbin

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

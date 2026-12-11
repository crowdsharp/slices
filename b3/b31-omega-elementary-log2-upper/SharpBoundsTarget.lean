module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/om/b31-omega-elementary-log2-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Elementary all-`n` bound `ω(n) ≤ C · log n / log 2` for all `n ≥ 2` (`C = 1` sharp at `n = 2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    (n.primeFactors.card : ℝ) ≤ C * (Real.log (n : ℝ) / Real.log 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num,?_⟩
  intro n hn
  have hnn : 0 < n := by omega
  have hpow : (2:ℕ) ^ n.primeFactors.card ≤ n := by
    calc
      _ = ∏ _ ∈ n.primeFactors, (2 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ n.primeFactors, p := by
        exact Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ n := Nat.le_of_dvd hnn (Nat.prod_primeFactors_dvd n)
  have he : (2:ℝ) ^ n.primeFactors.card ≤ (n:ℝ) := by exact_mod_cast hpow
  have hL := Real.log_le_log (by positivity : (0:ℝ) < (2:ℝ)^n.primeFactors.card) he
  rw [Real.log_pow] at hL
  rw [one_mul, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  exact hL

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ce/b55-central-binom-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Elementary Central Binomial Lower Bound:
    for all `n ≥ 0`, `C · 4^n / (2n + 1) ≤ C(2n, n)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, C * (4 : ℝ) ^ n / (2 * (n : ℝ) + 1) ≤ (Nat.choose (2 * n) n : ℝ)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n
  rw [one_mul]
  apply (div_le_iff₀ (by positivity)).mpr
  change (4:ℝ)^n ≤ (Nat.centralBinom n : ℝ) * (2*(n:ℝ)+1)
  cases n with
  | zero => norm_num
  | succ n =>
    have h := Nat.four_pow_le_two_mul_self_mul_centralBinom (n+1) (by omega)
    have h' : (4:ℝ)^(n+1) ≤ 2*((n+1:ℕ):ℝ)*(Nat.centralBinom (n+1):ℝ) := by exact_mod_cast h
    nlinarith only [h',Nat.cast_nonneg (α := ℝ) (Nat.centralBinom (n+1))]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

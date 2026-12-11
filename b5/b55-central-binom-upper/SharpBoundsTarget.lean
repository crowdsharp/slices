module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ce/b55-central-binom-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Elementary Central Binomial Upper Bound:
    for all `n ≥ 0`, `C(2n, n) ≤ C · 4^n / √(3n + 1)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, (Nat.choose (2 * n) n : ℝ) ≤ C * (4 : ℝ) ^ n / Real.sqrt (3 * (n : ℝ) + 1)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  have H (n : ℕ) : (Nat.centralBinom n : ℝ)^2*(3*(n:ℝ)+1) ≤ ((4:ℝ)^n)^2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
      have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have hrec : ((n:ℝ)+1)*(Nat.centralBinom (n+1):ℝ) =
          2*(2*(n:ℝ)+1)*(Nat.centralBinom n:ℝ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
      let q : ℝ := 2*(2*(n:ℝ)+1)/((n:ℝ)+1)
      have eq : (Nat.centralBinom (n+1):ℝ) = q*(Nat.centralBinom n:ℝ) := by
        dsimp only [q]
        field_simp [hn.ne'] <;> linarith only [hrec]
      have hq : q^2*(3*((n:ℝ)+1)+1) ≤ 16*(3*(n:ℝ)+1) := by
        dsimp only [q]
        apply le_of_mul_le_mul_right _ (sq_pos_of_pos hn)
        rw [div_pow]
        field_simp [hn.ne'] <;> nlinarith only [hn']
      push_cast
      rw [eq]
      calc
        _ = (q^2*(3*((n:ℝ)+1)+1))*(Nat.centralBinom n : ℝ)^2 := by ring
        _ ≤ (16*(3*(n:ℝ)+1))*(Nat.centralBinom n : ℝ)^2 :=
          mul_le_mul_of_nonneg_right hq (sq_nonneg _)
        _ ≤ 16*((4:ℝ)^n)^2 := by
          convert mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 16) using 1 <;> ring
        _ = _ := by rw [pow_succ]; ring
  intro n
  rw [one_mul]
  have hp : (0:ℝ) < 3*(n:ℝ)+1 := by positivity
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mpr
  change (Nat.centralBinom n : ℝ) * Real.sqrt (3*(n:ℝ)+1) ≤ (4:ℝ)^n
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt hp.le]
  exact H n

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

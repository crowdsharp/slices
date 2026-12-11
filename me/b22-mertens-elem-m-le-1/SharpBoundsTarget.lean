/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B22MertensElemMLe1Bound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B22MertensElemMLe1Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/me/b22-mertens-elem-m-le-1/ (exclude .lake/) -/

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for every `n ≥ 1`, `|∑_{k=1}^n μ(k) / k| ≤ C`
    (exact global sharp bound `C = 1`). -/
def B22MertensElemMLe1Bound (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ)| ≤ C

private theorem sumFloor (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) * ((n / k : ℕ) : ℝ)) = 1 := by
  have hi : (∑ k ∈ Finset.Ioc 0 n, ArithmeticFunction.moebius k * ((n/k : ℕ) : ℤ)) = 1 := by
    rw [← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum ArithmeticFunction.moebius n,
      ArithmeticFunction.moebius_mul_coe_zeta]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b hb hne
      simp [ArithmeticFunction.one_apply, hne]
    · intro h
      exact (h (Finset.mem_Ioc.mpr ⟨by decide, hn⟩)).elim
  rw [show Finset.Icc 1 n = Finset.Ioc 0 n by ext k; simp [Finset.mem_Icc, Finset.mem_Ioc]; omega]
  have hcast := congrArg (fun z : ℤ => (z : ℝ)) hi
  simpa only [Int.cast_one, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hcast

set_option maxHeartbeats 800000 in
theorem target_bound : B22MertensElemMLe1Bound 1 := by
  intro n hn
  let e (k : ℕ) : ℝ := (ArithmeticFunction.moebius k : ℝ) * ((n : ℝ) / k - ((n/k : ℕ) : ℝ))
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hf := sumFloor n hn
  have he (k : ℕ) : |e k| ≤ 1 := by
    have hv : ⌊(n : ℝ) / (k : ℝ)⌋₊ = n / k := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
    have h₀ : 0 ≤ (n : ℝ) / k - ((n/k : ℕ) : ℝ) := by
      rw [← hv]
      exact sub_nonneg.mpr (Nat.floor_le (by positivity))
    have h₁ : (n : ℝ) / k - ((n/k : ℕ) : ℝ) ≤ 1 := by
      rw [← hv]
      linarith only [Nat.lt_floor_add_one ((n : ℝ)/k)]
    have hμ : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))
    simpa only [e, abs_mul, abs_of_nonneg h₀, one_mul] using mul_le_mul hμ h₁ h₀ (by norm_num)
  have he₁ : e 1 = 0 := by simp [e]
  have hset : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hcard : ((Finset.Icc 2 n).card : ℝ) = (n : ℝ)-1 := by
    rw [Nat.card_Icc, show n+1-2 = n-1 by omega, Nat.cast_sub hn, Nat.cast_one]
  have herr : |∑ k ∈ Finset.Icc 1 n, e k| ≤ (n : ℝ)-1 := by
    rw [hset, Finset.sum_insert (by simp), he₁, zero_add]
    calc
      _ ≤ ∑ k ∈ Finset.Icc 2 n, |e k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc 2 n, (1 : ℝ) := Finset.sum_le_sum (fun k _ => he k)
      _ = _ := by simpa using hcard
  have heq : (n : ℝ) * (∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / k) =
      1 + ∑ k ∈ Finset.Icc 1 n, e k := by
    rw [← hf, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [e]
    ring
  apply le_of_mul_le_mul_left _ hnp
  rw [mul_one]
  calc
    _ = |(n : ℝ) * (∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / k)| := by
      rw [abs_mul, abs_of_pos hnp]
    _ = |(1 : ℝ) + ∑ k ∈ Finset.Icc 1 n, e k| := by rw [heq]
    _ ≤ (n : ℝ) := by
      have h := abs_add_le (1 : ℝ) (∑ k ∈ Finset.Icc 1 n, e k)
      rw [abs_one] at h
      linarith only [h, herr]

#print axioms target_bound

end SharpBounds

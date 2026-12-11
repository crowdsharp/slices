/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ed/b31-edp-c1-witness-length-11/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Certified maximal length `L ≥ C` (`C = 11` exact) of a `±1` sequence with homogeneous AP discrepancy `≤ 1`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (L : ℕ) (f : ℕ → ℤ), C ≤ (L : ℝ) ∧
    (∀ n, 1 ≤ n → n ≤ L → f n = 1 ∨ f n = -1) ∧
    ∀ d m : ℕ, 1 ≤ d → 1 ≤ m → m * d ≤ L → |∑ k ∈ Finset.Icc 1 m, f (k * d)| ≤ 1

private def sign11 (n : ℕ) : ℤ :=
  ([0, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1] : List ℤ)[n]?.getD 1

private theorem sign11_values (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 11) :
    sign11 n = 1 ∨ sign11 n = -1 := by
  have hfin : ∀ i : Fin 12, 1 ≤ i.val → sign11 i.val = 1 ∨ sign11 i.val = -1 := by
    decide +kernel
  exact hfin ⟨n, by omega⟩ hn

private theorem sign11_bound (d m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) (hb : m * d ≤ 11) :
    |∑ k ∈ Finset.Icc 1 m, sign11 (k * d)| ≤ 1 := by
  have hfin : ∀ d m : Fin 12, 1 ≤ d.val → 1 ≤ m.val → m.val * d.val ≤ 11 →
      |∑ k ∈ Finset.Icc 1 m.val, sign11 (k * d.val)| ≤ 1 := by
    decide +kernel
  have hd' : d < 12 := by
    have h := Nat.mul_le_mul_right d hm
    simp only [Nat.one_mul] at h
    omega
  have hm' : m < 12 := by
    have h := Nat.mul_le_mul_left m hd
    simp only [Nat.mul_one] at h
    omega
  exact hfin ⟨d, hd'⟩ ⟨m, hm'⟩ hd hm hb

theorem target_bound : target_pred 11 := by
  exact ⟨11, sign11, by norm_num, sign11_values, sign11_bound⟩

#print axioms target_bound

end SharpBounds

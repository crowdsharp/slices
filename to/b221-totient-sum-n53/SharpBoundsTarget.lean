import Mathlib.Data.Nat.Totient
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under to/b221-totient-sum-n53/ (exclude .lake/) -/


namespace SharpBounds

/-- Summatory Euler Totient Φ(53) = Σ_{k=1}^{53} φ(k) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.Icc 1 53, ((Nat.totient k) : ℝ))

theorem target_bound : target_pred (882) := by
  let count (a k : ℕ) : ℕ := Nat.rec 0 (fun j acc => acc + if a.Coprime j then 1 else 0) k
  have hcount (a k : ℕ) : count a k = ∑ j ∈ Finset.range k, if a.Coprime j then 1 else 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Finset.sum_range_succ]
      change count a k + (if a.Coprime k then 1 else 0) = _
      rw [ih]
  have hphi (k : ℕ) : k.totient = count k k := by
    rw [Nat.totient, Finset.card_filter, hcount]
  let total : ℕ → ℕ := Nat.rec 0 (fun k acc => acc + count (k + 1) (k + 1))
  have htotal (k : ℕ) : (∑ j ∈ Finset.Icc 1 k, j.totient) = total k := by
    simp only [hphi]
    induction k with
    | zero => simp [total]
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), ih]
  have hs : total 53 = 882 := rfl
  rw [← htotal] at hs
  exact le_of_eq (by exact_mod_cast hs.symm)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B23ErdosDiscrepancyC21160Bound (N : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B23ErdosDiscrepancyC21160Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/er/b23-erdos-discrepancy-c2-1160/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Nat.Bits
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec: there exists a `±1` sequence of length `L` with all homogeneous
    AP partial sums in `[-2, 2]` (Konev–Lisitsa 2014 exact optimum: `L = 1160`). -/
def B23ErdosDiscrepancyC21160Bound (N : ℝ) : Prop :=
  ∃ (n : ℕ) (f : ℕ → ℤ), (n : ℝ) ≤ N ∧ 1160 ≤ n ∧
    (∀ k, f k = 1 ∨ f k = -1) ∧
    ∀ d m : ℕ, 1 ≤ d → 1 ≤ m → d * m ≤ n →
      |∑ j ∈ Finset.Icc 1 m, f (j * d)| ≤ 2

private def signMask : ℕ := 2153648359038392519130087696186484785114366192422169582407470100690364393444546449454900291501077510247205886932348906966074440458222006592981773655813601723210749337234317232148958421613944057956003161124125424526915577849470470456843976505053585149328625241701136067998169571841917373711507855687015705769872787601297370667664567075902423346631273

private def sign (n : ℕ) : ℤ :=
  if signMask.testBit (n - 1) then 1 else -1

private def progression (d : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => progression d k + sign ((k + 1) * d)

private theorem progression_eq (d k : ℕ) :
    progression d k = ∑ j ∈ Finset.Icc 1 k, sign (j * d) := by
  induction k with
  | zero => simp [progression]
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega)]; simp [progression, ih]

private def checkPrefixes (d j : ℕ) (z : ℤ) : ℕ → Bool
  | 0 => decide (z.natAbs ≤ 2)
  | fuel + 1 => decide (z.natAbs ≤ 2) &&
      checkPrefixes d (j + 1) (z + sign ((j + 1) * d)) fuel

private theorem prefixes_sound (d fuel j : ℕ)
    (hc : checkPrefixes d j (progression d j) fuel = true)
    (m : ℕ) (hl : j ≤ m) (hu : m ≤ j + fuel) :
    (progression d m).natAbs ≤ 2 := by
  induction fuel generalizing j with
  | zero =>
    have he : m = j := by omega
    subst m
    simpa [checkPrefixes] using hc
  | succ fuel ih =>
    simp only [checkPrefixes, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases he : m = j
    · subst m
      exact hc.1
    · exact ih (j + 1) hc.2 (by omega) (by omega)

private def checkSteps (d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 => checkPrefixes d 0 0 (1160 / d) && checkSteps (d + 1) fuel

private theorem steps_sound (fuel start : ℕ) (h : checkSteps start fuel = true)
    (d : ℕ) (hl : start ≤ d) (hu : d < start + fuel) :
    checkPrefixes d 0 0 (1160 / d) = true := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    simp only [checkSteps, Bool.and_eq_true] at h
    by_cases he : d = start
    · subst d
      exact h.1
    · exact ih (start + 1) h.2 (by omega) (by omega)

set_option maxRecDepth 16384 in
private theorem all_steps : checkSteps 1 1160 = true := by decide +kernel

theorem target_bound : B23ErdosDiscrepancyC21160Bound 1160 := by
  refine ⟨1160, sign, by norm_num, le_rfl, ?_, ?_⟩
  · intro n
    unfold sign
    split <;> simp
  · intro d m hd hm hb
    rw [Nat.mul_comm] at hb
    have hd' : d < 1161 := by
      have h := Nat.mul_le_mul_right d hm
      simp only [Nat.one_mul] at h
      omega
    have hdiv : m ≤ 1160 / d := (Nat.le_div_iff_mul_le (by omega)).2 hb
    have hc := steps_sound 1160 1 all_steps d hd hd'
    have h := prefixes_sound d (1160 / d) 0 hc m (by omega) (by simpa using hdiv)
    rw [← progression_eq, ← Int.natCast_natAbs]
    exact_mod_cast h

#print axioms target_bound

end SharpBounds

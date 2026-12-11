/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b31-dirichlet-ap-mod6-equidist-100/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Certified lower bound `C` on `min(π(100; 6, 1), π(100; 6, 5))` (`C = 11` exact). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 1 100).filter (fun p => Nat.Prime p ∧ p % 6 = 1)).card : ℝ) ∧
  C ≤ (((Finset.Icc 1 100).filter (fun p => Nat.Prime p ∧ p % 6 = 5)).card : ℝ)

private def isPrime (n : ℕ) : Bool := decide (2 ≤ n ∧ n.minFac = n)

private theorem isPrime_correct (n : ℕ) : isPrime n = true ↔ n.Prime := by
  simp only [isPrime, decide_eq_true_eq, Nat.prime_def_minFac]

private def apTest (m r p : ℕ) : Bool := isPrime p && decide (p % m = r)

private def tally (m r x : ℕ) : ℕ := ((List.range' 1 x).filter (apTest m r)).length

private theorem tally_eq (m r x : ℕ) :
    ((Finset.Icc 1 x).filter (fun p => p.Prime ∧ p % m = r)).card = tally m r x := by
  classical
  let hits := (List.range' 1 x).filter (apTest m r)
  have range (p : ℕ) : p ∈ List.range' 1 x ↔ 1 ≤ p ∧ p ≤ x := by
    rw [List.mem_range']
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · intro hp
      exact ⟨p - 1, by omega, by omega⟩
  have he : (Finset.Icc 1 x).filter (fun p => p.Prime ∧ p % m = r) = hits.toFinset := by
    ext p
    simp only [hits, List.mem_toFinset, List.mem_filter, range, apTest,
      Bool.and_eq_true, decide_eq_true_eq, isPrime_correct, Finset.mem_filter, Finset.mem_Icc]
  have hn : (List.range' 1 x).Nodup := List.nodup_range'
  exact (congrArg Finset.card he).trans (List.toFinset_card_of_nodup (hn.filter _))

theorem target_bound : target_pred 11 := by
  unfold target_pred
  rw [tally_eq, tally_eq]
  have ha : tally 6 1 100 = 11 := by decide +kernel
  have hb : tally 6 5 100 = 12 := by decide +kernel
  norm_num [ha, hb]

#print axioms target_bound
end SharpBounds

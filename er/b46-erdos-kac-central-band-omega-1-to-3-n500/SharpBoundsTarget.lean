module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Simproc.Factors

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/er/b46-erdos-kac-central-band-omega-1-to-3-n500/ (exclude .lake/) -/


namespace SharpBounds

/-- Erdős–Kac Central Band Concentration #{3 ≤ n ≤ 500 : 1 ≤ ω(n) ≤ 3} ≥ C (493 of 498 Integers = 99.0%!) (`|{3 <= n <= 500 : 1 <= omega(n) <= 3}| >= C  (450 -> sharp 493)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 500).filter (fun n => 1 ≤ n.primeFactors.card ∧ n.primeFactors.card ≤ 3)).card : ℕ) : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (493) := by
  unfold target_pred
  let T : Finset ℕ := {210,330,390,420,462}
  let S := Finset.Icc 3 500 \ T
  have hT : T ⊆ Finset.Icc 3 500 := by decide
  have hsize : S.card = 493 := by
    rw [Finset.card_sdiff_of_subset hT, Nat.card_Icc, show T.card = 5 by decide]
  have hS : S ⊆ (Finset.Icc 3 500).filter (fun n => 1 ≤ n.primeFactors.card ∧ n.primeFactors.card ≤ 3) := by
    intro n hn
    have hi := Finset.mem_sdiff.mp hn
    refine Finset.mem_filter.mpr ⟨hi.1, ?_⟩
    obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hi.1
    have hnot := hi.2
    interval_cases n <;> first | (exact (hnot (by decide)).elim) |
      (norm_num [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat, List.toFinset_cons,
        List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty, Finset.mem_insert])
  have h := Finset.card_le_card hS
  rw [hsize] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

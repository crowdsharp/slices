module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b41-hasse-normalized-trace-max-y2-x3-minus2-p50/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Peak Normalized Hasse Ratio max_{5≤p≤50 Prime} a_p(E)² / (4p) ≤ C on E : y² = x³ − 2 (`max_{5 <= p <= 50 prime} (p - |E_aff(F_p)|)^2 / (4*p) <= C  (1 -> sharp 121/148 = 0.81756757...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p ∈ (Finset.Icc 5 50).filter Nat.Prime, (((p : ℝ) - ((((Finset.Icc 0 (p - 1) ×ˢ Finset.Icc 0 (p - 1)).filter (fun pt => (pt.2 ^ 2 + 2) % p = (pt.1 ^ 3) % p)).card : ℕ) : ℝ)) ^ 2) / (4 * (p : ℝ)) ≤ C

private def pointCount (p : ℕ) : ℕ :=
  ((List.range p).map (fun x => ((List.range p).map (fun y =>
    if (y^2 + 2) % p = x^3 % p then 1 else 0)).sum)).sum

private theorem pointCount_eq {p : ℕ} (hp : p ≠ 0) :
    ((Finset.Icc 0 (p-1) ×ˢ Finset.Icc 0 (p-1)).filter
      (fun pt => (pt.2^2 + 2) % p = pt.1^3 % p)).card = pointCount p := by
  rw [← Nat.range_eq_Icc_zero_sub_one p hp, Finset.card_filter, Finset.sum_product]
  rfl

set_option maxRecDepth 4096 in
theorem target_bound : target_pred (121 / 148) := by
  have h5 : pointCount 5 = 5 := rfl
  have h7 : pointCount 7 = 6 := rfl
  have h11 : pointCount 11 = 11 := rfl
  have h13 : pointCount 13 = 18 := rfl
  have h17 : pointCount 17 = 17 := rfl
  have h19 : pointCount 19 = 26 := rfl
  have h23 : pointCount 23 = 23 := rfl
  have h29 : pointCount 29 = 29 := rfl
  have h31 : pointCount 31 = 27 := rfl
  have h37 : pointCount 37 = 48 := rfl
  have h41 : pointCount 41 = 41 := rfl
  have h43 : pointCount 43 = 35 := rfl
  have h47 : pointCount 47 = 47 := rfl
  intro p hp
  obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hp
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hr
  rw [pointCount_eq (by omega : p ≠ 0)]
  interval_cases p <;> norm_num at hp <;> norm_num [h5, h7, h11, h13, h17, h19, h23, h29, h31, h37, h41, h43, h47]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

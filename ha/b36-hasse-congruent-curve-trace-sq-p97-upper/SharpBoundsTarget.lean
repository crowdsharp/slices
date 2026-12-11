import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b36-hasse-congruent-curve-trace-sq-p97-upper/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Hasse Normalized Frobenius Trace Square max_{3≤p≤97} a_p(E)² / (4p) ≤ C on E : y² = x³ − x (`max_{3 <= p <= 97 prime} (N_p(y^2 = x^3 - x) - p)^2 / (4 * p) <= C  (49 / 53 = 0.924528... at p = 53)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℕ, 3 ≤ p ∧ p ≤ 97 ∧ Nat.Prime p → (((((Finset.range p ×ˢ Finset.range p).filter (fun xy => (xy.2 ^ 2 + xy.1) % p = (xy.1 ^ 3) % p)).card : ℝ) - (p : ℝ)) ^ 2) ≤ C * (4 * (p : ℝ))

private def gridSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => gridSum f n + f n

private lemma gridSum_eq (f : ℕ → ℕ) (n : ℕ) :
    gridSum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp only [gridSum, Finset.range_zero, Finset.sum_empty]
  | succ n ih => rw [gridSum, ih, Finset.sum_range_succ]

private def pointCount (p : ℕ) : ℕ :=
  gridSum (fun x => gridSum (fun y => if (y ^ 2 + x) % p = (x ^ 3) % p then 1 else 0) p) p

private lemma pointCount_eq (p : ℕ) :
    (((Finset.range p ×ˢ Finset.range p).filter (fun xy => (xy.2 ^ 2 + xy.1) % p = xy.1 ^ 3 % p)).card)
      = pointCount p := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  simp only [pointCount, gridSum_eq]

set_option maxRecDepth 4096 in
private lemma points_3 : pointCount 3 = 3 := rfl

set_option maxRecDepth 4096 in
private lemma points_5 : pointCount 5 = 7 := rfl

set_option maxRecDepth 4096 in
private lemma points_7 : pointCount 7 = 7 := rfl

set_option maxRecDepth 4096 in
private lemma points_11 : pointCount 11 = 11 := rfl

set_option maxRecDepth 4096 in
private lemma points_13 : pointCount 13 = 7 := rfl

set_option maxRecDepth 4096 in
private lemma points_17 : pointCount 17 = 15 := rfl

set_option maxRecDepth 4096 in
private lemma points_19 : pointCount 19 = 19 := rfl

set_option maxRecDepth 4096 in
private lemma points_23 : pointCount 23 = 23 := rfl

set_option maxRecDepth 4096 in
private lemma points_29 : pointCount 29 = 39 := rfl

set_option maxRecDepth 4096 in
private lemma points_31 : pointCount 31 = 31 := rfl

set_option maxRecDepth 4096 in
private lemma points_37 : pointCount 37 = 39 := rfl

set_option maxRecDepth 4096 in
private lemma points_41 : pointCount 41 = 31 := rfl

set_option maxRecDepth 4096 in
private lemma points_43 : pointCount 43 = 43 := rfl

set_option maxRecDepth 4096 in
private lemma points_47 : pointCount 47 = 47 := rfl

set_option maxRecDepth 4096 in
private lemma points_53 : pointCount 53 = 39 := rfl

set_option maxRecDepth 4096 in
private lemma points_59 : pointCount 59 = 59 := rfl

set_option maxRecDepth 4096 in
private lemma points_61 : pointCount 61 = 71 := rfl

set_option maxRecDepth 4096 in
private lemma points_67 : pointCount 67 = 67 := rfl

set_option maxRecDepth 4096 in
private lemma points_71 : pointCount 71 = 71 := rfl

set_option maxRecDepth 4096 in
private lemma points_73 : pointCount 73 = 79 := rfl

set_option maxRecDepth 4096 in
private lemma points_79 : pointCount 79 = 79 := rfl

set_option maxRecDepth 4096 in
private lemma points_83 : pointCount 83 = 83 := rfl

set_option maxRecDepth 4096 in
private lemma points_89 : pointCount 89 = 79 := rfl

set_option maxRecDepth 4096 in
private lemma points_97 : pointCount 97 = 79 := rfl

theorem target_bound : target_pred (49/53) := by
  intro p hp
  rw [pointCount_eq]
  rcases hp with ⟨hl, hu, hp⟩
  interval_cases p <;> norm_num at hp
  all_goals norm_num [points_3, points_5, points_7, points_11, points_13, points_17, points_19, points_23, points_29, points_31, points_37, points_41, points_43, points_47, points_53, points_59, points_61, points_67, points_71, points_73, points_79, points_83, points_89, points_97]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

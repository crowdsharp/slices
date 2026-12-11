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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bs/b44-bsd-curve-37a1-point-surplus-p50-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Mestre–Nagao Affine Point Surplus ∑_{p≤47, p≠37} (#E_{37a1}^{aff}(𝔽_p) − p) ≥ C on Rank-1 Curve 37a1 (`sum_{p <= 47 prime, p != 37} (#{(x,y) in F_p^2 : y^2 + y = x^3 - x} - p) >= C  (20 -> sharp 27)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 2 47).filter (fun p => Nat.Prime p ∧ p ≠ 37)).sum (fun p => ((((Finset.Icc 0 (p - 1) ×ˢ Finset.Icc 0 (p - 1)).filter (fun xy => (xy.2 ^ 2 + xy.2) % p = (xy.1 ^ 3 + p ^ 2 - xy.1) % p)).card : ℤ) - (p : ℤ)))) : ℝ)

private def gridSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => gridSum f n + f n

private lemma gridSum_eq (f : ℕ → ℕ) (n : ℕ) :
    gridSum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp only [gridSum, Finset.range_zero, Finset.sum_empty]
  | succ n ih => rw [gridSum, ih, Finset.sum_range_succ]

private def pointCount (p : ℕ) : ℕ :=
  gridSum (fun x => gridSum (fun y => if (y ^ 2 + y) % p = (x ^ 3 + p ^ 2 - x) % p then 1 else 0) p) p

private lemma pointCount_eq (p : ℕ) :
    (((Finset.range p ×ˢ Finset.range p).filter (fun xy => (xy.2 ^ 2 + xy.2) % p = (xy.1 ^ 3 + p ^ 2 - xy.1) % p)).card)
      = pointCount p := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  simp only [pointCount, gridSum_eq]

private lemma pointCount_icc (p : ℕ) (hp : p ≠ 0) :
    (((Finset.Icc 0 (p - 1) ×ˢ Finset.Icc 0 (p - 1)).filter (fun xy => (xy.2 ^ 2 + xy.2) % p = (xy.1 ^ 3 + p ^ 2 - xy.1) % p)).card)
      = pointCount p := by
  simpa only [Nat.range_eq_Icc_zero_sub_one p hp] using pointCount_eq p

set_option maxRecDepth 4096 in
private lemma points_2 : pointCount 2 = 4 := rfl

private lemma rawPoints_2 : (((Finset.Icc 0 (2 - 1) ×ˢ Finset.Icc 0 (2 - 1)).filter (fun xy => (xy.2 ^ 2 + xy.2) % 2 = (xy.1 ^ 3 + 2 ^ 2 - xy.1) % 2)).card) = 4 :=
  (pointCount_icc 2 (by decide)).trans points_2

set_option maxRecDepth 4096 in
private lemma points_3 : pointCount 3 = 6 := rfl

private lemma rawPoints_3 : (((Finset.Icc 0 (3 - 1) ×ˢ Finset.Icc 0 (3 - 1)).filter (fun xy => (xy.2 ^ 2 + xy.2) % 3 = (xy.1 ^ 3 + 3 ^ 2 - xy.1) % 3)).card) = 6 :=
  (pointCount_icc 3 (by decide)).trans points_3

set_option maxRecDepth 4096 in
private lemma points_5 : pointCount 5 = 7 := rfl

private lemma rawPoints_5 : (((Finset.Icc 0 (5 - 1) ×ˢ Finset.Icc 0 (5 - 1)).filter (fun xy => (xy.2 ^ 2 + xy.2) % 5 = (xy.1 ^ 3 + 5 ^ 2 - xy.1) % 5)).card) = 7 :=
  (pointCount_icc 5 (by decide)).trans points_5

set_option maxRecDepth 4096 in
private lemma points_7 : pointCount 7 = 8 := rfl

private lemma rawPoints_7 : (((Finset.Icc 0 (7 - 1) ×ˢ Finset.Icc 0 (7 - 1)).filter (fun xy => (xy.2 ^ 2 + xy.2) % 7 = (xy.1 ^ 3 + 7 ^ 2 - xy.1) % 7)).card) = 8 :=
  (pointCount_icc 7 (by decide)).trans points_7

set_option maxRecDepth 4096 in
private lemma points_11 : pointCount 11 = 16 := rfl

private lemma rawPoints_11 : (((Finset.Icc 0 (11 - 1) ×ˢ Finset.Icc 0 (11 - 1)).filter (fun xy => (xy.2 ^ 2 + xy.2) % 11 = (xy.1 ^ 3 + 11 ^ 2 - xy.1) % 11)).card) = 16 :=
  (pointCount_icc 11 (by decide)).trans points_11

set_option maxRecDepth 4096 in
private lemma points_13 : pointCount 13 = 15 := rfl

private lemma rawPoints_13 : (((Finset.Icc 0 (13 - 1) ×ˢ Finset.Icc 0 (13 - 1)).filter (fun xy => (xy.2 ^ 2 + xy.2) % 13 = (xy.1 ^ 3 + 13 ^ 2 - xy.1) % 13)).card) = 15 :=
  (pointCount_icc 13 (by decide)).trans points_13

set_option maxRecDepth 4096 in
private lemma points_17 : pointCount 17 = 17 := rfl

private lemma rawPoints_17 : (((Finset.Icc 0 (17 - 1) ×ˢ Finset.Icc 0 (17 - 1)).filter (fun xy => (xy.2 ^ 2 + xy.2) % 17 = (xy.1 ^ 3 + 17 ^ 2 - xy.1) % 17)).card) = 17 :=
  (pointCount_icc 17 (by decide)).trans points_17

set_option maxRecDepth 4096 in
private lemma points_19 : pointCount 19 = 19 := rfl

private lemma rawPoints_19 : (((Finset.Icc 0 (19 - 1) ×ˢ Finset.Icc 0 (19 - 1)).filter (fun xy => (xy.2 ^ 2 + xy.2) % 19 = (xy.1 ^ 3 + 19 ^ 2 - xy.1) % 19)).card) = 19 :=
  (pointCount_icc 19 (by decide)).trans points_19

set_option maxRecDepth 4096 in
private lemma points_23 : pointCount 23 = 21 := rfl

private lemma rawPoints_23 : (((Finset.Icc 0 (23 - 1) ×ˢ Finset.Icc 0 (23 - 1)).filter (fun xy => (xy.2 ^ 2 + xy.2) % 23 = (xy.1 ^ 3 + 23 ^ 2 - xy.1) % 23)).card) = 21 :=
  (pointCount_icc 23 (by decide)).trans points_23

set_option maxRecDepth 4096 in
private lemma points_29 : pointCount 29 = 23 := rfl

private lemma rawPoints_29 : (((Finset.Icc 0 (29 - 1) ×ˢ Finset.Icc 0 (29 - 1)).filter (fun xy => (xy.2 ^ 2 + xy.2) % 29 = (xy.1 ^ 3 + 29 ^ 2 - xy.1) % 29)).card) = 23 :=
  (pointCount_icc 29 (by decide)).trans points_29

set_option maxRecDepth 4096 in
private lemma points_31 : pointCount 31 = 35 := rfl

private lemma rawPoints_31 : (((Finset.Icc 0 (31 - 1) ×ˢ Finset.Icc 0 (31 - 1)).filter (fun xy => (xy.2 ^ 2 + xy.2) % 31 = (xy.1 ^ 3 + 31 ^ 2 - xy.1) % 31)).card) = 35 :=
  (pointCount_icc 31 (by decide)).trans points_31

set_option maxRecDepth 4096 in
private lemma points_41 : pointCount 41 = 50 := rfl

private lemma rawPoints_41 : (((Finset.Icc 0 (41 - 1) ×ˢ Finset.Icc 0 (41 - 1)).filter (fun xy => (xy.2 ^ 2 + xy.2) % 41 = (xy.1 ^ 3 + 41 ^ 2 - xy.1) % 41)).card) = 50 :=
  (pointCount_icc 41 (by decide)).trans points_41

set_option maxRecDepth 4096 in
private lemma points_43 : pointCount 43 = 41 := rfl

private lemma rawPoints_43 : (((Finset.Icc 0 (43 - 1) ×ˢ Finset.Icc 0 (43 - 1)).filter (fun xy => (xy.2 ^ 2 + xy.2) % 43 = (xy.1 ^ 3 + 43 ^ 2 - xy.1) % 43)).card) = 41 :=
  (pointCount_icc 43 (by decide)).trans points_43

set_option maxRecDepth 4096 in
private lemma points_47 : pointCount 47 = 56 := rfl

private lemma rawPoints_47 : (((Finset.Icc 0 (47 - 1) ×ˢ Finset.Icc 0 (47 - 1)).filter (fun xy => (xy.2 ^ 2 + xy.2) % 47 = (xy.1 ^ 3 + 47 ^ 2 - xy.1) % 47)).card) = 56 :=
  (pointCount_icc 47 (by decide)).trans points_47

private lemma primeTable :
    ((Finset.Icc 2 47).filter (fun p => Nat.Prime p ∧ p ≠ 37)) =
      ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47} : Finset ℕ) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hl, hu⟩, hp⟩
    interval_cases p <;> norm_num at hp
    all_goals norm_num [Finset.mem_insert, Finset.mem_singleton]
  · intro hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem target_bound : target_pred (27) := by
  unfold target_pred
  rw [primeTable]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, rawPoints_2, rawPoints_3, rawPoints_5, rawPoints_7, rawPoints_11, rawPoints_13, rawPoints_17, rawPoints_19, rawPoints_23, rawPoints_29, rawPoints_31, rawPoints_41, rawPoints_43, rawPoints_47]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

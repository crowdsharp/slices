import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b36-congruent-curve-bsd-euler-prefix-29-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Partial BSD Local-Point Product ∏_{3≤p≤29} #E(𝔽_p) / p ≤ C for E : y² = x³ − x (`prod_{3 <= p <= 29 prime} (N_p(y^2 = x^3 - x) + 1) / p <= C  (503316480 / 215656441 = 2.333881...)`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 3 29).filter Nat.Prime).prod (fun p => (((((Finset.range p ×ˢ Finset.range p).filter (fun xy => (xy.2 ^ 2 + xy.1) % p = (xy.1 ^ 3) % p)).card + 1 : ℕ) : ℝ) / (p : ℝ)))) ≤ C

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
private theorem pointCounts :
    pointCount 3 = 3 ∧ pointCount 5 = 7 ∧ pointCount 7 = 7 ∧
    pointCount 11 = 11 ∧ pointCount 13 = 7 ∧ pointCount 17 = 15 ∧
    pointCount 19 = 19 ∧ pointCount 23 = 23 ∧ pointCount 29 = 39 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem primeTable :
    ((Finset.Icc 3 29).filter Nat.Prime) = ({3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) := by
  decide +kernel

theorem target_bound : target_pred (503316480/215656441) := by
  unfold target_pred
  rw [primeTable]
  obtain ⟨h3, h5, h7, h11, h13, h17, h19, h23, h29⟩ := pointCounts
  norm_num [Finset.prod_insert, Finset.prod_singleton, pointCount_eq,
    h3, h5, h7, h11, h13, h17, h19, h23, h29]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

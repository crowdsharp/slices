import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-hamming-ball-packing-q2-n21-t1/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-hamming-ball-packing-q2-n21-t1` — Coding Theory · 2-ary Sphere Packing):
    2-ary Disjoint Radius-1 Hamming-Sphere Packing Bound in 𝔽_2^21 (Ball Volume 22).
    Exact integer disjoint-ball packing capacity ⌊2^21 / V_2(21, 1)⌋ = 95325 in (Fin 21 → Fin 2) where V_2(21, 1) = 22, tightening the Singleton bound 524288. -/
def target_pred (C : ℝ) : Prop :=
  ∀ (k : ℕ) (balls : Fin k → Finset (Fin 21 → Fin 2)),
    (∀ i : Fin k, 22 ≤ (balls i).card) →
    (∀ i j : Fin k, i ≠ j → Disjoint (balls i) (balls j)) →
    (k : ℝ) ≤ C

theorem target_bound : target_pred (95325) := by
  classical
  intro k balls hcard hdis
  have hpair : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint balls :=
    fun i _ j _ hij => hdis i j hij
  have hlarge : k * 22 ≤ ∑ i : Fin k, (balls i).card := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) fun i _ => hcard i)
  have htotal := ((Finset.univ : Finset (Fin k)).biUnion balls).card_le_univ
  rw [Finset.card_biUnion hpair, Fintype.card_pi_const, Fintype.card_fin] at htotal
  norm_num only [Nat.reducePow] at htotal
  have hk : k ≤ 95325 := by omega
  exact_mod_cast hk

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

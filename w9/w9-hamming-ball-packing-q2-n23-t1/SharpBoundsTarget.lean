import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-hamming-ball-packing-q2-n23-t1/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-hamming-ball-packing-q2-n23-t1` — Coding Theory · 2-ary Sphere Packing):
    2-ary Disjoint Radius-1 Hamming-Sphere Packing Bound in 𝔽_2^23 (Ball Volume 24).
    Exact integer disjoint-ball packing capacity ⌊2^23 / V_2(23, 1)⌋ = 349525 in (Fin 23 → Fin 2) where V_2(23, 1) = 24, tightening the Singleton bound 2097152. -/
def target_pred (C : ℝ) : Prop :=
  ∀ (k : ℕ) (balls : Fin k → Finset (Fin 23 → Fin 2)),
    (∀ i : Fin k, 24 ≤ (balls i).card) →
    (∀ i j : Fin k, i ≠ j → Disjoint (balls i) (balls j)) →
    (k : ℝ) ≤ C

theorem target_bound : target_pred (349525) := by
  classical
  intro k balls hcard hdis
  have hpair : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint balls :=
    fun i _ j _ hij => hdis i j hij
  have hlarge : k * 24 ≤ ∑ i : Fin k, (balls i).card := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) fun i _ => hcard i)
  have htotal := ((Finset.univ : Finset (Fin k)).biUnion balls).card_le_univ
  rw [Finset.card_biUnion hpair, Fintype.card_pi_const, Fintype.card_fin] at htotal
  norm_num only [Nat.reducePow] at htotal
  have hk : k ≤ 349525 := by omega
  exact_mod_cast hk

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Field.ZMod

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B23GreenTaoKApCommonDiffModBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B23GreenTaoKApCommonDiffModBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under gr/b23-green-tao-k-ap-common-diff-mod/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: if `p + j·d` (`0 ≤ j < k`) are all prime with `p > k` and `d > 0`,
    then every prime `q ≤ k` divides `d` (hence `k# ∣ d`). -/
def B23GreenTaoKApCommonDiffModBound (C : ℝ) : Prop :=
  C = 1 ∧ ∀ k p d : ℕ, 2 ≤ k → 0 < d → k < p →
    (∀ j < k, (p + j * d).Prime) →
    ∀ q : ℕ, q.Prime → q ≤ k → q ∣ d

theorem target_bound : B23GreenTaoKApCommonDiffModBound (1) := by
  refine ⟨rfl, ?_⟩
  intro k p d _ _ hkp hprimes q hq hqk
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  by_contra hnot
  have hd : (d : ZMod q) ≠ 0 := fun h => hnot ((ZMod.natCast_eq_zero_iff d q).mp h)
  let t : ZMod q := -(p : ZMod q) / (d : ZMod q)
  have ht : t.val < k := t.val_lt.trans_le hqk
  have hz : ((p + t.val * d : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    dsimp [t]
    rw [div_mul_cancel₀ _ hd, add_neg_cancel]
  have heq := (Nat.prime_dvd_prime_iff_eq hq (hprimes t.val ht)).mp
    ((ZMod.natCast_eq_zero_iff _ q).mp hz)
  have hpq : p ≤ q := heq.symm ▸ Nat.le_add_right p (t.val * d)
  exact (not_le_of_gt (lt_of_le_of_lt hqk hkp)) hpq

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

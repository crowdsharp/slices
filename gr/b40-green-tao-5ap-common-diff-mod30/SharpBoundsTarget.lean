import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under gr/b40-green-tao-5ap-common-diff-mod30/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimum Common Difference d ≥ C of Any 5-Term Prime Progression with Initial Prime p > 5 (`min{d >= 1 : exists p > 5, forall j in [0..4], Prime(p + j*d)} >= C  (6 -> sharp 30 = 2*3*5)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p d : ℕ, 5 < p → 1 ≤ d → (∀ j ∈ Finset.Icc 0 4, Nat.Prime (p + j * d)) → C ≤ (d : ℝ)

private theorem prime_dvd_diff {k p d q : ℕ} (hkp : k < p)
    (hprimes : ∀ j < k, (p + j * d).Prime)
    (hq : Nat.Prime q) (hqk : q ≤ k) : q ∣ d := by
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

private theorem thirty_dvd_diff {p d : ℕ} (hp : 5 < p)
    (h : ∀ j < 5, (p + j * d).Prime) : 30 ∣ d := by
  have h₂ : 2 ∣ d := prime_dvd_diff hp h Nat.prime_two (by decide)
  have h₃ : 3 ∣ d := prime_dvd_diff hp h Nat.prime_three (by decide)
  have h₅ : 5 ∣ d := prime_dvd_diff hp h Nat.prime_five (by decide)
  have h₆ : 6 ∣ d := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h₂ h₃
  exact (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd h₆ h₅

theorem target_bound : target_pred (30) := by
  intro p d hp hd h
  have hdvd := thirty_dvd_diff hp (fun j hj =>
    h j (Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_of_lt_succ hj⟩))
  exact_mod_cast Nat.le_of_dvd hd hdvd

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

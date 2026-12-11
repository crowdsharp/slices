import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pr/b34-prime-ap-common-diff-primorial-div/ (exclude .lake/) -/


namespace SharpBounds

/-- Primorial Divisibility Modulus for Prime k-Term Arithmetic Progressions With Starting Prime p > k (k = 5) (`For primes p > 5 and d >= 1, if p, p+d, p+2d, p+3d, p+4d are all prime then C | d  (exact C = 30)`). -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ (∀ (p d : ℕ), 5 < p → 1 ≤ d → (∀ j ∈ Finset.range 5, Nat.Prime (p + j * d)) → ∃ m : ℕ, (d : ℝ) = (m : ℝ) * C) ∧ ∃ (p d : ℕ), 5 < p ∧ 1 ≤ d ∧ (∀ j ∈ Finset.range 5, Nat.Prime (p + j * d)) ∧ (d : ℝ) ≤ C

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
  refine ⟨by norm_num, ?_, 7, 30, by decide, by decide, ?_, le_rfl⟩
  · intro p d hp _ h
    obtain ⟨m, hm⟩ := thirty_dvd_diff hp (fun j hj => h j (Finset.mem_range.mpr hj))
    exact ⟨m, by exact_mod_cast hm.trans (Nat.mul_comm 30 m)⟩
  · intro j hj
    have h := Finset.mem_range.mp hj
    interval_cases j <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

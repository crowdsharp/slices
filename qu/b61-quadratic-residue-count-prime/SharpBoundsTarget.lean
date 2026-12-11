/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/qu/b61-quadratic-residue-count-prime/ (exclude .lake/) -/

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Commute
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Exact quadratic residue count modulo odd primes `p`: `|(Finset.Ico 1 p).image (fun a => a^2 % p)| ≥ C * (p - 1)` (`C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2 < p →
    C * ((p : ℝ) - 1) ≤ ((((Finset.Ico 1 p).image (fun a => (a * a) % p)).card) : ℝ)

theorem target_bound : target_pred (1 / 2) := by
  intro p hp hlarge
  letI : Fact p.Prime := ⟨hp⟩
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  let A := Finset.Icc 1 (p / 2)
  let f := fun a : ℕ => (a * a) % p
  have hinj : Set.InjOn f (A : Set ℕ) := by
    intro a ha b hb he
    have han := Finset.mem_Icc.mp (show a ∈ A from ha)
    have hbn := Finset.mem_Icc.mp (show b ∈ A from hb)
    have hmul : (a : ZMod p) * (a : ZMod p) = (b : ZMod p) * (b : ZMod p) := by
      simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff' (a * a) (b * b) p).mpr he
    rcases mul_self_eq_mul_self_iff.mp hmul with h | h
    · have hm := (ZMod.natCast_eq_natCast_iff' a b p).mp h
      simpa only [Nat.mod_eq_of_lt (show a < p by omega),
        Nat.mod_eq_of_lt (show b < p by omega)] using hm
    · have hz : ((a + b : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_add, h, neg_add_cancel]
      have hdiv := (ZMod.natCast_eq_zero_iff (a + b) p).mp hz
      have := Nat.le_of_dvd (show 0 < a + b by omega) hdiv
      omega
  have hsub : A ⊆ Finset.Ico 1 p := by
    intro a ha
    have han := Finset.mem_Icc.mp ha
    exact Finset.mem_Ico.mpr ⟨han.1, by omega⟩
  have hc := Finset.card_le_card (Finset.image_subset_image (f := f) hsub)
  rw [Finset.card_image_of_injOn hinj] at hc
  have hA : A.card = p / 2 := by simp [A]
  rw [hA] at hc
  have hcR : ((p / 2 : ℕ) : ℝ) ≤
      (((Finset.Ico 1 p).image f).card : ℝ) := by exact_mod_cast hc
  have hhalf : (p : ℝ) = 2 * ((p / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show p = 2 * (p / 2) + 1 by omega)
  change (1 / 2 : ℝ) * ((p : ℝ) - 1) ≤ (((Finset.Ico 1 p).image f).card : ℝ)
  linarith

#print axioms target_bound

end SharpBounds

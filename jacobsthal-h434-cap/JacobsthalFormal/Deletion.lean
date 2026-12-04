import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace JacobsthalFormal

/-- Actual coprime integers in an arbitrary integer interval `(a,b]`. -/
def survivors (m : ℕ) (a b : ℤ) : Finset ℤ :=
  (Finset.Ioc a b).filter fun z => Nat.Coprime z.natAbs m

def intervalCount (m : ℕ) (a b : ℤ) : ℕ := (survivors m a b).card

/-- Multiplication by a positive integer coprime to `D` bijects the smaller
    interval with the `D`-coprime multiples in the original interval. -/
theorem multiples_image (p D : ℕ) (hp : 0 < p) (hcop : Nat.Coprime p D) (a b : ℤ) :
    (survivors D (a / p) (b / p)).image (fun k : ℤ => k * p) =
      (survivors D a b).filter (fun z => (p : ℤ) ∣ z) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  ext z
  simp only [Finset.mem_image, survivors, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨k, ⟨⟨ha, hb⟩, hk⟩, rfl⟩
    refine ⟨⟨⟨(Int.ediv_lt_iff_lt_mul hpz).mp ha,
      (Int.le_ediv_iff_mul_le hpz).mp hb⟩, ?_⟩, dvd_mul_left _ _⟩
    simpa only [Int.natAbs_mul, Int.natAbs_ofNat] using (Nat.coprime_mul_iff_left.mpr ⟨hk, hcop⟩)
  · rintro ⟨⟨⟨ha, hb⟩, hz⟩, hd⟩
    obtain ⟨k, rfl⟩ := hd
    refine ⟨k, ⟨⟨?_, ?_⟩, ?_⟩, mul_comm _ _⟩
    · apply (Int.ediv_lt_iff_lt_mul hpz).mpr
      simpa only [mul_comm] using ha
    · apply (Int.le_ediv_iff_mul_le hpz).mpr
      simpa only [mul_comm] using hb
    · simp only [Int.natAbs_mul, Int.natAbs_ofNat, Nat.coprime_mul_iff_left] at hz
      exact hz.2

/-- Full deletion identity, not a finite-input test. It holds for negative,
    zero and positive endpoints and also for empty intervals. -/
theorem prime_deletion_identity (p D : ℕ) (hp : Nat.Prime p)
    (hcop : Nat.Coprime p D) (a b : ℤ) :
    intervalCount (p * D) a b + intervalCount D (a / p) (b / p) =
      intervalCount D a b := by
  have hmul := multiples_image p D hp.pos hcop a b
  have hcard : ((survivors D a b).filter (fun z => (p : ℤ) ∣ z)).card =
      intervalCount D (a / p) (b / p) := by
    rw [← hmul, Finset.card_image_of_injective]
    · rfl
    · intro x y hxy
      exact mul_right_cancel₀ (by exact_mod_cast hp.ne_zero) hxy
  have hother : (survivors D a b).filter (fun z => ¬ (p : ℤ) ∣ z) =
      survivors (p * D) a b := by
    ext z
    simp only [survivors, Finset.mem_filter, Finset.mem_Ioc,
      Nat.coprime_mul_iff_right, Int.natCast_dvd]
    have he : Nat.Coprime z.natAbs p ↔ ¬ p ∣ z.natAbs :=
      Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    rw [he]
    tauto
  have h := Finset.filter_card_add_filter_neg_card_eq_card
    (s := survivors D a b) (fun z => (p : ℤ) ∣ z)
  rw [hcard, hother] at h
  simpa only [intervalCount, Nat.add_comm] using h

/-- The subtraction formulation in Lemma 2.2(4) of the paper. -/
theorem prime_deletion_sub (p D : ℕ) (hp : Nat.Prime p)
    (hcop : Nat.Coprime p D) (a b : ℤ) :
    intervalCount (p * D) a b = intervalCount D a b -
      intervalCount D (a / p) (b / p) := by
  have h := prime_deletion_identity p D hp hcop a b
  omega

end JacobsthalFormal

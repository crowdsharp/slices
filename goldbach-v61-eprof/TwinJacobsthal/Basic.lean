import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Core definitions keep the paper's quantification over ALL integer translations.
`PairedBound m L` is the defining upper-bound property, not an assumed value of j₂.
`PairedExact m L` states that L is the least positive such bound.
-/
namespace TwinJacobsthal

/-- Both entries are coprime to the modulus. -/
def PairGood (m : ℕ) (a b : ℤ) : Prop :=
  Int.gcd a m = 1 ∧ Int.gcd b m = 1

/-- Definition 1.1(2), expressed as the upper-bound property. -/
def PairedBound (m L : ℕ) : Prop :=
  0 < L ∧ ∀ a b : ℤ, a % 2 = b % 2 →
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ L ∧ PairGood m (a + q) (b + q)

/-- Exactness includes the universal upper bound and its minimality. -/
def PairedExact (m L : ℕ) : Prop :=
  PairedBound m L ∧ ∀ K, PairedBound m K → L ≤ K

/-- The fixed even-shift version, using two gcd tests. -/
def ShiftBound (m h L : ℕ) : Prop :=
  0 < L ∧ ∀ a : ℤ, ∃ q : ℕ, 1 ≤ q ∧ q ≤ L ∧
    PairGood m (a + q) (a + q + 2 * h)

/-- Certificate of a gap, including good endpoints and every interior point. -/
def GapCertificate (m a b gap : ℕ) : Prop :=
  0 < gap ∧ a % 2 = b % 2 ∧
  Nat.gcd a m = 1 ∧ Nat.gcd b m = 1 ∧
  Nat.gcd (a + gap) m = 1 ∧ Nat.gcd (b + gap) m = 1 ∧
  ∀ q ∈ List.range gap, q ≠ 0 →
    ¬ (Nat.gcd (a + q) m = 1 ∧ Nat.gcd (b + q) m = 1)

instance (m a b g : ℕ) : Decidable (GapCertificate m a b g) :=
  inferInstanceAs (Decidable (0 < g ∧ a % 2 = b % 2 ∧
    Nat.gcd a m = 1 ∧ Nat.gcd b m = 1 ∧
    Nat.gcd (a + g) m = 1 ∧ Nat.gcd (b + g) m = 1 ∧
    ∀ q ∈ List.range g, q ≠ 0 →
      ¬ (Nat.gcd (a + q) m = 1 ∧ Nat.gcd (b + q) m = 1)))

theorem pairedBound_mono {m L K : ℕ} (h : PairedBound m L) (hLK : L ≤ K) :
    PairedBound m K := by
  refine ⟨lt_of_lt_of_le h.1 hLK, ?_⟩
  intro a b hab
  obtain ⟨q, hq, hqL, hg⟩ := h.2 a b hab
  exact ⟨q, hq, hqL.trans hLK, hg⟩

/-- Corollary 2.2(1): every paired bound is a fixed even-shift bound. -/
theorem shiftBound_of_pairedBound {m L : ℕ} (h : ℕ) (hb : PairedBound m L) :
    ShiftBound m h L := by
  refine ⟨hb.1, ?_⟩
  intro a
  obtain ⟨q, hq, hqL, hg⟩ := hb.2 a (a + 2 * h) (by omega)
  refine ⟨q, hq, hqL, ?_⟩
  simpa only [PairGood, add_assoc, add_left_comm, add_comm] using hg

/-- A verified gap rules out every shorter universal paired bound. -/
theorem GapCertificate.lower_bound {m a b gap L : ℕ}
    (hc : GapCertificate m a b gap) (hb : PairedBound m L) : gap ≤ L := by
  rcases hc with ⟨hg, hp, _, _, _, _, hc⟩
  have hp' : (a : ℤ) % 2 = (b : ℤ) % 2 := by exact_mod_cast hp
  obtain ⟨q, hq, hqL, hgood⟩ := hb.2 a b hp'
  by_contra h
  have hqg : q < gap := by omega
  apply hc q (List.mem_range.mpr hqg) (by omega)
  simpa only [PairGood, ← Int.natCast_add, Int.gcd_natCast_natCast] using hgood

theorem pairedExact_of_certificate {m a b gap : ℕ}
    (hc : GapCertificate m a b gap) (hb : PairedBound m gap) : PairedExact m gap :=
  ⟨hb, fun _ hK => hc.lower_bound hK⟩

theorem pairedExact_unique {m L K : ℕ} (hL : PairedExact m L) (hK : PairedExact m K) :
    L = K := Nat.le_antisymm (hL.2 K hK.1) (hK.2 L hL.1)

end TwinJacobsthal

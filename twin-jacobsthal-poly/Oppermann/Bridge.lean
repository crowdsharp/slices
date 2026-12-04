import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
The elementary semiprime bridge from Lemma 2.1.
The prime-gap input is an explicit hypothesis, never an axiom.
All intervals below are open intervals in the natural numbers.
-/
namespace Oppermann

def omega (a : ℕ) : ℕ := a.primeFactorsList.length

def Lower (n a : ℕ) : Prop := n ^ 2 < a ∧ a < n * (n + 1)
def Upper (n a : ℕ) : Prop := n * (n + 1) < a ∧ a < (n + 1) ^ 2

def BothAlmostPrime (k n : ℕ) : Prop :=
  (∃ a, Lower n a ∧ omega a ≤ k) ∧ (∃ a, Upper n a ∧ omega a ≤ k)

/-- Every consecutive prime pair starting below `X` has gap at most `G`. -/
def GapBound (G X : ℕ) : Prop :=
  ∀ q q', q.Prime → q'.Prime → q < q' →
    (∀ r, q < r → r < q' → ¬ r.Prime) → q < X → q' ≤ q + G

theorem omega_prime {p : ℕ} (hp : p.Prime) : omega p = 1 := by
  simp [omega, Nat.primeFactorsList_prime hp]

theorem omega_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    omega (p * q) = 2 := by
  have h := (Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq
  simpa [omega, Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] using h

theorem bothAlmostPrime_mono {k l n : ℕ} (hkl : k ≤ l)
    (h : BothAlmostPrime k n) : BothAlmostPrime l n := by
  obtain ⟨⟨a, ha, hka⟩, ⟨b, hb, hkb⟩⟩ := h
  exact ⟨⟨a, ha, hka.trans hkl⟩, ⟨b, hb, hkb.trans hkl⟩⟩

/-- The initial observation in Lemma 2.1, in the integer form sufficient here. -/
theorem prime_after_integer {G X m : ℕ} (hgap : GapBound G X)
    (hm : 2 ≤ m) (hmX : m < X) :
    ∃ q, q.Prime ∧ m < q ∧ q ≤ m + G := by
  have hex : ∃ q, m < q ∧ q.Prime := by
    obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (m + 1)
    exact ⟨q, by omega, hprime⟩
  let q := Nat.find hex
  have hq : m < q ∧ q.Prime := Nat.find_spec hex
  let p := Nat.findGreatest Nat.Prime m
  have hp : p.Prime := Nat.findGreatest_spec hm Nat.prime_two
  have hpm : p ≤ m := Nat.findGreatest_le m
  have hcon : ∀ r, p < r → r < q → ¬ r.Prime := by
    intro r hpr hrq hr
    by_cases hrm : r ≤ m
    · exact Nat.findGreatest_is_greatest hpr hrm hr
    · exact Nat.find_min hex hrq ⟨by omega, hr⟩
  have h := hgap p q hp hq.2 (by omega) hcon (by omega)
  exact ⟨q, hq.2, hq.1, by omega⟩

/-- An integer division version avoids all rounding ambiguity at open endpoints. -/
theorem rescale_interval {G X p a b : ℕ} (hgap : GapBound G X)
    (hp : 0 < p) (ha : 2 * p ≤ a) (haX : a < p * X)
    (hwidth : a + p * G < b) :
    ∃ q, q.Prime ∧ a < p * q ∧ p * q < b := by
  have hm : 2 ≤ a / p := (Nat.le_div_iff_mul_le hp).2 ha
  have hmX : a / p < X := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [mul_comm] using haX)
  obtain ⟨q, hq, hlow, hupp⟩ := prime_after_integer hgap hm hmX
  have hleft : a < p * q := by
    simpa [mul_comm] using (Nat.div_lt_iff_lt_mul hp).1 hlow
  have hprod := Nat.mul_le_mul_left p hupp
  have hdiv : p * (a / p) ≤ a := by
    simpa [mul_comm] using Nat.div_mul_le_self a p
  refine ⟨q, hq, hleft, ?_⟩
  nlinarith

/-- Lemma 2.1, with both witnesses and their exact factor counts. -/
theorem simultaneous_half_interval_rescaling
    {G X p lo hi n : ℕ} (hgap : GapBound G X) (hG : 2 ≤ G)
    (hp : p.Prime) (hlo : p * G < lo) (hhi : (hi + 1) ^ 2 < p * X)
    (hnlo : lo ≤ n) (hnhi : n ≤ hi) :
    ∃ qm qp, qm.Prime ∧ qp.Prime ∧ Lower n (p * qm) ∧ Upper n (p * qp) ∧
      omega (p * qm) = 2 ∧ omega (p * qp) = 2 := by
  have hpn : p * G < n := lt_of_lt_of_le hlo hnlo
  have hn2p : 2 * p < n := by
    have h := Nat.mul_le_mul_left p hG
    nlinarith
  have hnsq : (n + 1) ^ 2 ≤ (hi + 1) ^ 2 := by nlinarith
  have hx : (n + 1) ^ 2 < p * X := hnsq.trans_lt hhi
  obtain ⟨qm, hqm, hmlo, hmhi⟩ := rescale_interval hgap hp.pos
    (a := n ^ 2) (b := n * (n + 1)) (by nlinarith) (by nlinarith) (by nlinarith)
  obtain ⟨qp, hqp, hplo, hphi⟩ := rescale_interval hgap hp.pos
    (a := n * (n + 1)) (b := (n + 1) ^ 2) (by nlinarith) (by nlinarith) (by nlinarith)
  exact ⟨qm, qp, hqm, hqp, ⟨hmlo, hmhi⟩, ⟨hplo, hphi⟩,
    omega_mul_primes hp hqm, omega_mul_primes hp hqp⟩

theorem block_bothAlmostPrime {G X p lo hi n : ℕ}
    (hgap : GapBound G X) (hG : 2 ≤ G) (hp : p.Prime)
    (hlo : p * G < lo) (hhi : (hi + 1) ^ 2 < p * X)
    (hnlo : lo ≤ n) (hnhi : n ≤ hi) : BothAlmostPrime 2 n := by
  obtain ⟨qm, qp, _, _, hm, hp', hmo, hpo⟩ :=
    simultaneous_half_interval_rescaling hgap hG hp hlo hhi hnlo hnhi
  exact ⟨⟨p * qm, hm, hmo.le⟩, ⟨p * qp, hp', hpo.le⟩⟩

end Oppermann

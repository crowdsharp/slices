import TwinJacobsthal.Goldbach
import TwinJacobsthal.PrimeSupport

namespace TwinJacobsthal

/-- A prime pair strictly below the midpoint, with the exceptional left entry 1 allowed. -/
def CanonicalPrimePair (N h : ℕ) : Prop :=
  1 ≤ h ∧ h < N / 2 ∧ (h = 1 ∨ Nat.Prime h) ∧ Nat.Prime (N-h) ∧
    Nat.Coprime (h*(N-h)) 6

theorem canonicalPrimePair_noncolliding {N h p : ℕ}
    (heven : N % 2 = 0) (hh : CanonicalPrimePair N h)
    (hp : Nat.Prime p) (hside : p = h ∨ p = N-h) : ¬ p ∣ N/2 := by
  rcases hh with ⟨hpos, hhalf, _, hq, _⟩
  have hn : 0 < N/2 := by omega
  have hN : N = 2*(N/2) := by omega
  intro hd
  rcases hside with rfl | rfl
  · have hdN : p ∣ N := by rw [hN]; exact dvd_mul_of_dvd_right hd 2
    have hdq : p ∣ N-p := Nat.dvd_sub hdN (dvd_refl p)
    have heq := (hq.eq_one_or_self_of_dvd p hdq).resolve_left hp.ne_one
    omega
  · have := Nat.le_of_dvd hn hd
    omega

/-- A vanished Goldbach count forces a noncolliding support prime in each pair. -/
theorem canonicalPrimePair_hit {N P h : ℕ}
    (heven : N % 2 = 0) (hh : CanonicalPrimePair N h)
    (hzero : goldbachCount P N = 0) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ P ∧ ¬ p ∣ N/2 ∧ (p = h ∨ p = N-h) := by
  have hcop : ¬ Nat.Coprime (h*(N-h)) P := by
    intro hc
    have hpos := (goldbachCount_pos_iff P N).mpr
      ⟨h, hh.1, Nat.le_of_lt hh.2.1,
        Nat.coprime_mul_iff_right.mpr ⟨hh.2.2.2.2, hc⟩⟩
    omega
  obtain ⟨p, hp, hprod, hP⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  have hs : p = h ∨ p = N-h := by
    rcases hp.dvd_mul.mp hprod with hleft | hright
    · left
      rcases hh.2.2.1 with hone | hprime
      · rw [hone] at hleft
        exact False.elim (hp.not_dvd_one hleft)
      · exact (hprime.eq_one_or_self_of_dvd p hleft).resolve_left hp.ne_one
    · right
      exact (hh.2.2.2.1.eq_one_or_self_of_dvd p hright).resolve_left hp.ne_one
  exact ⟨p, hp, hP, canonicalPrimePair_noncolliding heven hh hp hs, hs⟩

/-- Distinct canonical pairs require distinct noncolliding prime factors. -/
theorem noncolliding_card_ge_prime_pairs {N P : ℕ} (hs : Finset ℕ)
    (heven : N % 2 = 0) (hN : 2 ≤ N) (hP : Squarefree P)
    (hpairs : ∀ h ∈ hs, CanonicalPrimePair N h)
    (hzero : goldbachCount P N = 0) :
    hs.card ≤ (P / Nat.gcd P (N/2)).primeFactors.card := by
  classical
  have hit (h : hs) := canonicalPrimePair_hit heven (hpairs h h.property) hzero
  choose p hprime hdP hnoncoll hside using hit
  let f : hs → {p // p ∈ P.primeFactors \ (N/2).primeFactors} := fun h =>
    ⟨p h, Finset.mem_sdiff.mpr
      ⟨(Nat.mem_primeFactors_of_ne_zero hP.ne_zero).mpr ⟨hprime h, hdP h⟩,
       fun hm => hnoncoll h ((Nat.mem_primeFactors_of_ne_zero (by omega)).mp hm).2⟩⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have heq : p a = p b := congrArg Subtype.val hab
    have ha := (hpairs a a.property).2.1
    have hb := (hpairs b b.property).2.1
    apply Subtype.ext
    rcases hside a with hla | hra <;> rcases hside b with hlb | hrb <;> omega
  have hc := Finset.card_le_card_of_injective hinj
  rw [Nat.primeFactors_div_gcd hP (by omega)]
  exact hc

theorem not_goldbachAdmissible_of_prime_pairs {N k : ℕ} (hs : Finset ℕ)
    (hpairs : ∀ h ∈ hs, CanonicalPrimePair N h) (hcard : k < hs.card) :
    ¬ GoldbachAdmissible k N := by
  rintro ⟨heven, hN, P, hP, _, hk, hzero⟩
  have := noncolliding_card_ge_prime_pairs hs heven (by omega) hP hpairs hzero
  omega

end TwinJacobsthal

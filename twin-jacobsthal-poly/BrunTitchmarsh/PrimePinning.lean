import BrunTitchmarsh.Wheel

/-! The first-prime pinning argument from Lemma 3.1(2). -/
namespace BrunTitchmarsh
open Finset

theorem pin_offset_lt_ceil {x y : ℝ} {p₁ p : ℕ}
    (hx : x < (p₁ : ℝ)) (hp₁ : p₁ ≤ p) (hp : (p : ℝ) ≤ x + y) :
    p - p₁ < ⌈y⌉₊ := by
  have hceil := Nat.le_ceil y
  have hdiff : ((p - p₁ : ℕ) : ℝ) = (p : ℝ) - p₁ := Nat.cast_sub hp₁
  have hlt : ((p - p₁ : ℕ) : ℝ) < (⌈y⌉₊ : ℝ) := by linarith
  exact_mod_cast hlt

theorem prime_coprime_of_factors_le {Q r p : ℕ} (hp : p.Prime)
    (hQ : ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ r) (hpr : r < p) : p.Coprime Q := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hdiv
  have := hQ p hp hdiv
  omega

theorem pinned_card_le_block {s : Finset ℕ} {Q p₁ n : ℕ} (hp₁ : 0 < p₁)
    (hs : ∀ p ∈ s, p₁ ≤ p ∧ p - p₁ < n ∧ p.Coprime Q) :
    (s.card : ℤ) ≤ block Q (p₁ - 1) n := by
  let t := (range n).filter (fun i => (p₁ - 1 + i + 1).Coprime Q)
  have hc : s.card ≤ t.card := by
    apply card_le_card_of_injOn (fun p => p - p₁)
    · intro p hp
      obtain ⟨hl, hn, hcop⟩ := hs p hp
      have he : p₁ - 1 + (p - p₁) + 1 = p := by omega
      exact mem_filter.mpr ⟨mem_range.mpr hn, by simpa only [he] using hcop⟩
    · intro a ha b hb he
      dsimp only at he
      have ha' := (hs a ha).1
      have hb' := (hs b hb).1
      omega
  have he : block Q (p₁ - 1) n = (t.card : ℤ) := by
    simp only [block, unitIndicator, sum_boole, t]
  rw [he]
  exact_mod_cast hc

/-- Any finite set of primes pinned at its first member fits in one wheel block. -/
theorem pinned_primes_le_envelope {s : Finset ℕ} {Q r p₁ : ℕ} {x y : ℝ}
    (hQ : 0 < Q) (hfactors : ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ r)
    (hp₁ : r < p₁) (hfirst : x < (p₁ : ℝ))
    (hs : ∀ p ∈ s, p.Prime ∧ p₁ ≤ p ∧ (p : ℝ) ≤ x + y) :
    s.card ≤ upperEnvelope Q ⌈y⌉₊ := by
  have hblock : (s.card : ℤ) ≤ block Q (p₁ - 1) ⌈y⌉₊ := by
    apply pinned_card_le_block (by omega)
    intro p hp
    obtain ⟨hprime, hmin, hupper⟩ := hs p hp
    exact ⟨hmin, pin_offset_lt_ceil hfirst hmin hupper,
      prime_coprime_of_factors_le hprime hfactors (by omega)⟩
  have henv := block_le_upperEnvelope hQ (p₁ - 1) ⌈y⌉₊
  exact_mod_cast hblock.trans henv

/-- Exactly the primes in the real half-open interval (x, x+y]. -/
noncomputable def primeInterval (x y : ℝ) : Finset ℕ := by
  classical
  exact (range (⌊x + y⌋₊ + 1)).filter (fun p => p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + y)

theorem mem_primeInterval {x y : ℝ} {p : ℕ} :
    p ∈ primeInterval x y ↔ p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + y := by
  classical
  simp only [primeInterval, mem_filter, mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨by have := Nat.le_floor h.2.2; omega, h⟩

/-- The x ≥ r specialization requires no separate first-prime hypothesis. -/
theorem primeInterval_card_le_envelope {Q r : ℕ} {x y : ℝ} (hQ : 0 < Q)
    (hfactors : ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ r) (hx : (r : ℝ) ≤ x) :
    (primeInterval x y).card ≤ upperEnvelope Q ⌈y⌉₊ := by
  classical
  by_cases hs : (primeInterval x y).Nonempty
  · let p₁ := (primeInterval x y).min' hs
    have hp₁ := mem_primeInterval.mp ((primeInterval x y).min'_mem hs)
    have hpr : r < p₁ := by exact_mod_cast (lt_of_le_of_lt hx hp₁.2.1)
    apply pinned_primes_le_envelope hQ hfactors hpr hp₁.2.1
    intro p hp
    have hm := mem_primeInterval.mp hp
    exact ⟨hm.1, (primeInterval x y).min'_le p hp, hm.2.2⟩
  · have he := not_nonempty_iff_eq_empty.mp hs
    simp only [he, card_empty, Nat.zero_le]

theorem prime_factors_30030_le (q : ℕ) (hq : q.Prime) (hd : q ∣ 30030) : q ≤ 13 := by
  rw [show 30030 = 2 * 3 * 5 * 7 * 11 * 13 by norm_num] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with (((((h | h) | h) | h) | h) | h)
  all_goals have hle := Nat.le_of_dvd (by norm_num) h
  all_goals omega

/-- The wheel-30030 bound used for the manuscript's shifted-origin regime. -/
theorem primeInterval_card_le_30030 {x y : ℝ} (hx : 13 ≤ x) :
    (primeInterval x y).card ≤ upperEnvelope 30030 ⌈y⌉₊ :=
  primeInterval_card_le_envelope (by norm_num) prime_factors_30030_le hx

end BrunTitchmarsh

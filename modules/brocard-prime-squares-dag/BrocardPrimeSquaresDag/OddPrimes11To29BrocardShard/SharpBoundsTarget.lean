import BrocardPrimeSquaresDag.Specs
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace BrocardPrimeSquaresDag.OddPrimes11To29BrocardShard

open BrocardPrimeSquaresDag.Specs

private def PrimeBetween (p q k : ℕ) : Prop :=
  p ^ 2 < k ∧ k < q ^ 2 ∧ Nat.Prime k

private theorem fourPrimes (p q : ℕ) (hq : p + 2 ≤ q) (a b c d : ℕ)
    (h : a < b ∧ b < c ∧ c < d ∧ PrimeBetween p (p + 2) a ∧
      PrimeBetween p (p + 2) b ∧ PrimeBetween p (p + 2) c ∧ PrimeBetween p (p + 2) d) :
    4 ≤ ((Finset.Ioo (p ^ 2) (q ^ 2)).filter Nat.Prime).card := by
  obtain ⟨hab, hbc, hcd, ha, hb, hc, hd⟩ := h
  have hi {k : ℕ} (hk : PrimeBetween p (p + 2) k) :
      k ∈ (Finset.Ioo (p ^ 2) (q ^ 2)).filter Nat.Prime := by
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨hk.1, hk.2.1.trans_le (Nat.pow_le_pow_left hq 2)⟩, hk.2.2⟩
  have hs : ({a,b,c,d} : Finset ℕ) ⊆ (Finset.Ioo (p ^ 2) (q ^ 2)).filter Nat.Prime := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact hi ha
    · exact hi hb
    · exact hi hc
    · exact hi hd
  have hcard : ({a,b,c,d} : Finset ℕ).card = 4 := by
    have hac : a ≠ c := (hab.trans hbc).ne
    have had : a ≠ d := (hab.trans (hbc.trans hcd)).ne
    have hbd : b ≠ d := (hbc.trans hcd).ne
    simp [Finset.card_insert_of_notMem, hab.ne, hbc.ne, hcd.ne, hac, had, hbd]
  exact hcard ▸ Finset.card_le_card hs

theorem brocard_p11_to_29_ok : BrocardPrimeSquaresDag.Specs.OddPrimes11To29BrocardShardSpec := by
  intro p q hpq hp11 hp29
  obtain ⟨hp, hq, _, hpq, _⟩ := hpq
  have hgap : p + 2 ≤ q := by
    obtain ⟨u, hu⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨v, hv⟩ := hq.odd_of_ne_two (by omega)
    omega
  have hpCases : p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 := by
    interval_cases p <;> norm_num at hp <;> norm_num
  rcases hpCases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fourPrimes 11 q hgap 127 131 137 139 (by norm_num [PrimeBetween])
  · exact fourPrimes 13 q hgap 173 179 181 191 (by norm_num [PrimeBetween])
  · exact fourPrimes 17 q hgap 293 307 311 313 (by norm_num [PrimeBetween])
  · exact fourPrimes 19 q hgap 367 373 379 383 (by norm_num [PrimeBetween])
  · exact fourPrimes 23 q hgap 541 547 557 563 (by norm_num [PrimeBetween])
  · exact fourPrimes 29 q hgap 853 857 859 863 (by norm_num [PrimeBetween])

end BrocardPrimeSquaresDag.OddPrimes11To29BrocardShard

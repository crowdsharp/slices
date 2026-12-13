import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bounded Prime Gaps Stepping-Stone Lemma — Maynard–Tao W-Trick: Existence of v₀ mod W Coprime to Every Shifted Tuple Element (`lemma-bpg-w-trick-coprime-progression`):
    By CRT and admissibility of H, there exists a residue class v₀ mod W such that v₀ + h is coprime to W for every h ∈ H, eliminating all small prime obstructions in the sieve. -/
def w_trick_coprime_progression : Prop :=
  ∀ (H : Finset ℕ) (P : Finset ℕ),
    (∀ p ∈ P, Nat.Prime p) →
    (∀ p ∈ P, (H.image (fun h => h % p)).card < p) →
    ∃ v0 : ℕ, ∀ p ∈ P, ∀ h ∈ H, ¬ (p ∣ (v0 + h))

theorem target_lemma : w_trick_coprime_progression := by
  classical
  intro H P hprime hadm
  have miss (p : ℕ) (hp : p ∈ P) :
      ∃ r : ℕ, r < p ∧ r ∉ H.image (fun h => h % p) := by
    obtain ⟨r, hr, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (t := Finset.range p) (by simpa only [Finset.card_range] using hadm p hp)
    exact ⟨r, Finset.mem_range.mp hr, hm⟩
  choose r hr hmiss using miss
  let a (p : ℕ) := if hp : p ∈ P then p - r p hp else 0
  have hcop : Set.Pairwise (↑P : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
  obtain ⟨v, hv⟩ := Nat.chineseRemainderOfFinset a id P
    (fun p hp => (hprime p hp).ne_zero) hcop
  refine ⟨v, ?_⟩
  intro p hp h hh hd
  have hv' : v ≡ p - r p hp [MOD p] := by simpa [a, hp] using hv p hp
  have hzero : p - r p hp + r p hp ≡ 0 [MOD p] := by
    rw [Nat.sub_add_cancel (hr p hp).le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)
  have hres := hv'.add_left_cancel ((Nat.modEq_zero_iff_dvd.mpr hd).trans hzero.symm)
  apply hmiss p hp
  exact Finset.mem_image.mpr ⟨h, hh, by simpa [Nat.ModEq, Nat.mod_eq_of_lt (hr p hp)] using hres⟩

#print axioms target_lemma
end CrowdSharp.Lemmas

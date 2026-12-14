import PerfectEulerCuboidDag.Specs
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace PerfectEulerCuboidDag.UniqueOddAndFourDivisibleEliminator

private theorem sq_residues (n : ℕ) :
    (n%2 = 1 → n^2%16 = 1 ∨ n^2%16 = 9) ∧
      (n%2 = 0 → (4 ∣ n ∧ n^2%16 = 0) ∨ n^2%16 = 4) := by
  have h2 : n%2 = (n%16)%2 := by omega
  have h4 : n%4 = (n%16)%4 := by omega
  rw [Nat.dvd_iff_mod_eq_zero,h2,h4,Nat.pow_mod]
  have hlt : n%16 < 16 := Nat.mod_lt _ (by decide)
  interval_cases (n%16) <;> decide

private theorem face {a b d : ℕ} (h : a^2+b^2=d^2) :
    ¬ (a%2 = 1 ∧ b%2 = 1) ∧ (a%2 = 1 → 4 ∣ b) ∧ (b%2 = 1 → 4 ∣ a) := by
  have hSum : (a^2%16 + b^2%16)%16 = d^2%16 := by
    rw [← Nat.add_mod,h]
  have hAll (n : ℕ) : n^2%16 = 0 ∨ n^2%16 = 1 ∨ n^2%16 = 4 ∨ n^2%16 = 9 := by
    by_cases h2 : n%2 = 0
    · rcases (sq_residues n).2 h2 with ⟨_,h⟩|h <;> omega
    · have hr := (sq_residues n).1 (by omega)
      omega
  have hD := hAll d
  have ha := sq_residues a
  have hb := sq_residues b
  have hNot : ¬ (a%2 = 1 ∧ b%2 = 1) := by
    intro ⟨ha2,hb2⟩
    have hA := ha.1 ha2
    have hB := hb.1 hb2
    omega
  refine ⟨hNot,?_,?_⟩
  · intro ha2
    have hb0 : b%2 = 0 := by omega
    rcases hb.2 hb0 with ⟨hdvd,_⟩|hB
    · exact hdvd
    · have hA := ha.1 ha2
      omega
  · intro hb2
    have ha0 : a%2 = 0 := by omega
    rcases ha.2 ha0 with ⟨hdvd,_⟩|hA
    · exact hdvd
    · have hB := hb.1 hb2
      omega

theorem unique_odd_four_div_cuboid_ok : PerfectEulerCuboidDag.Specs.UniqueOddAndFourDivisibleEliminatorSpec := by
  intro a b c hCube hGcd
  obtain ⟨_,_,_,⟨d,hd⟩,⟨e,he⟩,⟨f,hf⟩,_⟩ := hCube
  have hab := face hd
  have hac := face he
  have hbc := face hf
  have hSome : a%2 = 1 ∨ b%2 = 1 ∨ c%2 = 1 := by
    by_contra hNone
    have ha : 2 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hb : 2 ∣ b := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hc : 2 ∣ c := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hg := Nat.dvd_gcd (Nat.dvd_gcd ha hb) hc
    rw [hGcd] at hg
    omega
  rcases hSome with ha|hb|hc
  · have hb := hab.2.1 ha
    have hc := hac.2.1 ha
    exact ⟨by omega, Or.inl ⟨ha,hb,hc⟩⟩
  · have ha := hab.2.2 hb
    have hc := hbc.2.1 hb
    exact ⟨by omega, Or.inr (Or.inl ⟨hb,ha,hc⟩)⟩
  · have ha := hac.2.2 hc
    have hb := hbc.2.2 hc
    exact ⟨by omega, Or.inr (Or.inr ⟨hc,ha,hb⟩)⟩


end PerfectEulerCuboidDag.UniqueOddAndFourDivisibleEliminator

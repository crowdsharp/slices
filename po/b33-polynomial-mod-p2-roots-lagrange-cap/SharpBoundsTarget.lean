import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Lagrange–Hensel Prime-Square Root Cap for Discriminant-Nondividing Primes on Monic Degree-d Polynomials (`#{0 <= x < p^2 : p^2 | (x^3 + 2)} <= C = 3  for every prime p >= 5`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → (((Finset.range (p ^ 2)).filter (fun x => (p ^ 2) ∣ (x ^ 3 + 2))).card : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

open scoped Polynomial

private theorem nonzero_cast {p n : ℕ} (hn : 0 < n) (h : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro h₀
  exact h.not_ge (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp h₀))

private theorem root_mod {p x : ℕ} (hx : p^2 ∣ (x^3+2)) :
    (x : ZMod p)^3 + 2 = 0 := by
  have hpp : p ∣ p^2 := by exact ⟨p,pow_two p⟩
  have hz := (ZMod.natCast_eq_zero_iff (x^3+2) p).mpr (hpp.trans hx)
  push_cast at hz
  exact hz

private theorem lift_unique {p x y : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hx : x < p^2) (hy : y < p^2) (hrx : p^2 ∣ (x^3+2)) (hry : p^2 ∣ (y^3+2))
    (hred : (x : ZMod p) = y) : x = y := by
  have hpn : (p : ℤ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hc := (ZMod.natCast_eq_natCast_iff x y p).mp hred
  obtain ⟨k, hk⟩ := hc.dvd
  have hrx' : (p : ℤ)^2 ∣ (x:ℤ)^3+2 := by exact_mod_cast hrx
  have hry' : (p : ℤ)^2 ∣ (y:ℤ)^3+2 := by exact_mod_cast hry
  obtain ⟨w, hw⟩ := dvd_sub hry' hrx'
  let g : ℤ := (y:ℤ)^2+(y:ℤ)*(x:ℤ)+(x:ℤ)^2
  have hf : (p:ℤ)*(k*g) = (p:ℤ)*(p*w) := by
    calc
      _ = ((y:ℤ)-x)*g := by rw [hk]; ring
      _ = ((y:ℤ)^3+2)-((x:ℤ)^3+2) := by dsimp [g]; ring
      _ = _ := by rw [hw]; ring
  have he := congrArg (fun n : ℤ => (n : ZMod p)) (mul_left_cancel₀ hpn hf)
  push_cast at he
  rw [ZMod.natCast_self, zero_mul] at he
  have h₂ := nonzero_cast (p := p) (n := 2) (by decide) (by omega)
  have h₃ := nonzero_cast (p := p) (n := 3) (by decide) (by omega)
  have hz : (x : ZMod p) ≠ 0 := by
    intro hx'
    have hh := root_mod hrx
    rw [hx'] at hh
    simp only [zero_pow (by decide : 3 ≠ 0), zero_add] at hh
    exact h₂ hh
  have hg : (g : ZMod p) ≠ 0 := by
    have hg' : (g : ZMod p) = (3 : ZMod p)*(x:ZMod p)^2 := by
      dsimp [g]
      push_cast
      rw [← hred]
      ring
    rw [hg']
    exact mul_ne_zero h₃ (pow_ne_zero _ hz)
  have hk' : (k : ZMod p) = 0 := (mul_eq_zero.mp he).resolve_right hg
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp hk'
  have hm : x ≡ y [MOD p^2] := by
    apply Nat.modEq_iff_dvd.mpr
    use t
    push_cast
    rw [hk, ht]
    ring
  rw [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hm
  exact hm

theorem target_bound : target_pred (3) := by
  intro p hp hlo
  letI : Fact p.Prime := ⟨hp⟩
  let f : (ZMod p)[X] := Polynomial.X^3 + Polynomial.C 2
  let S := (Finset.range (p^2)).filter (fun x => p^2 ∣ (x^3+2))
  have fmonic : f.Monic := Polynomial.monic_X_pow_add_C _ (by decide)
  have fdeg : f.natDegree = 3 := Polynomial.natDegree_X_pow_add_C
  have hS : S.card ≤ 3 := by
    have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) (S : Set ℕ) := by
      intro x hx y hy h
      obtain ⟨hxr, hxroot⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyr, hyroot⟩ := Finset.mem_filter.mp hy
      exact lift_unique hlo (Finset.mem_range.mp hxr) (Finset.mem_range.mp hyr) hxroot hyroot h
    have hsub : S.image (fun x : ℕ => (x : ZMod p)) ⊆ f.roots.toFinset := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots fmonic.ne_zero]
      simpa [Polynomial.IsRoot, f] using root_mod (Finset.mem_filter.mp hx).2
    calc
      S.card = (S.image (fun x : ℕ => (x : ZMod p))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ 3 := fdeg ▸ Polynomial.card_roots' f
  exact_mod_cast hS

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

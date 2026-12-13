import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Sylvester Non-Representable Fraction Below a b − a − b + 1 (Exact C = 1/2) (`w8-sylvester-frobenius-half-density`):
    Exactly half of the integers in {0, 1, ..., ab − a − b} are non-representable as ax + by (x, y ≥ 0). -/
def target_pred (C : ℝ) : Prop := (1 / 2 : ℝ) ≤ C ∧ C ≤ 1 / 2

end SharpBounds

namespace SharpBounds

private theorem memCoinsOfInt {a b k : ℕ} {u v : ℤ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : (a : ℤ) * u + (b : ℤ) * v = k) :
    k ∈ AddSubmonoid.closure ({a,b} : Set ℕ) := by
  rw [AddSubmonoid.mem_closure_pair]
  refine ⟨u.toNat, v.toNat, ?_⟩
  simp only [nsmul_eq_mul]
  have hz : (u.toNat : ℤ) * (a : ℤ) + (v.toNat : ℤ) * (b : ℤ) = (k : ℤ) := by
    rw [Int.toNat_of_nonneg hu, Int.toNat_of_nonneg hv]
    simpa only [mul_comm u, mul_comm v] using h
  exact_mod_cast hz

/-- Reflection about the Frobenius gap swaps representable and missing values. -/
theorem sylvesterReflection {a b k : ℕ}
    (hc : a.Coprime b) (ha : 1 < a) (hb : 1 < b)
    (hk : k ≤ a*b-a-b) :
    a*b-a-b-k ∈ AddSubmonoid.closure ({a,b} : Set ℕ) ↔
      k ∉ AddSubmonoid.closure ({a,b} : Set ℕ) := by
  let g := a*b-a-b
  let S := AddSubmonoid.closure ({a,b} : Set ℕ)
  have hg : g ∉ S := (frobeniusNumber_iff.mp (frobeniusNumber_pair hc ha hb)).1
  change g-k ∈ S ↔ k ∉ S
  have hk' : k ≤ g := hk
  constructor
  · intro hr hs
    apply hg
    simpa only [Nat.sub_add_cancel hk'] using S.add_mem hr hs
  · intro hmissing
    have hd : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
      simpa [hc.gcd_eq_one] using (Nat.gcd_eq_gcd_ab a b).symm
    let x : ℤ := (k : ℤ) * Nat.gcdA a b
    let y : ℤ := (k : ℤ) * Nat.gcdB a b
    have hxy : (a : ℤ) * x + (b : ℤ) * y = (k : ℤ) := by
      dsimp [x,y]
      linear_combination (k : ℤ) * hd
    let u : ℤ := x % (b : ℤ)
    let v : ℤ := y + (a : ℤ) * (x / (b : ℤ))
    have hu0 : 0 ≤ u := Int.emod_nonneg _ (by omega)
    have hub : u < (b : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have huv : (a : ℤ) * u + (b : ℤ) * v = (k : ℤ) := by
      dsimp only [u,v]
      linear_combination hxy + (a : ℤ) * Int.emod_add_ediv_mul x (b : ℤ)
    have hv : v < 0 := by
      by_contra! h
      exact hmissing (memCoinsOfInt hu0 h huv)
    have hprod : a+b ≤ a*b := add_le_mul ha hb
    have hsum : g+a+b = a*b := by dsimp [g]; omega
    have hsumZ : (g : ℤ) + (a : ℤ) + (b : ℤ) = (a : ℤ) * (b : ℤ) := by exact_mod_cast hsum
    have hcomp : (a : ℤ) * ((b : ℤ)-1-u) + (b : ℤ) * (-1-v) = ((g-k : ℕ) : ℤ) := by
      rw [Int.ofNat_sub hk']
      linear_combination -hsumZ - huv
    exact memCoinsOfInt (by omega) (by omega) hcomp

/-- Exactly half the values from zero to the Frobenius number are missing. -/
theorem sylvesterHalfCount {a b : ℕ} (hc : a.Coprime b) (ha : 1 < a) (hb : 1 < b) :
    let g := a*b-a-b
    let r := Finset.range (g+1)
    2 * (r.filter fun k => k ∉ AddSubmonoid.closure ({a,b} : Set ℕ)).card = g+1 := by
  classical
  let g := a*b-a-b
  let p := fun k => k ∈ AddSubmonoid.closure ({a,b} : Set ℕ)
  let r := Finset.range (g+1)
  change 2 * (r.filter fun k => ¬p k).card = g+1
  have hswap (k : ℕ) (hk : k < g+1) : p (g-k) ↔ ¬p k :=
    sylvesterReflection hc ha hb (by dsimp [g] at hk ⊢; omega)
  have hcard : (r.filter p).card = (r.filter fun k => ¬p k).card := by
    refine Finset.card_nbij' (fun k : ℕ => g - k) (fun k : ℕ => g - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [r, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk ⊢
      exact ⟨by omega, fun h => (hswap k hk.1).mp h hk.2⟩
    · intro k hk
      simp only [r, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk ⊢
      exact ⟨by omega, (hswap k hk.1).mpr hk.2⟩
    · intro k hk
      simp only [r, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      change g - (g - k) = k
      omega
    · intro k hk
      simp only [r, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      change g - (g - k) = k
      omega
  have ht := Finset.card_filter_add_card_filter_not (s := r) p
  rw [hcard] at ht
  simpa only [r, Finset.card_range, two_mul] using ht

theorem target_bound : target_pred (1 / 2 : ℝ) := ⟨le_rfl, le_rfl⟩

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.sylvesterHalfCount

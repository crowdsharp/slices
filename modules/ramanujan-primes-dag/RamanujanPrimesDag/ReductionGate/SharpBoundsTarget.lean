import RamanujanPrimesDag.Specs
import Mathlib.Data.Nat.PrimeFin

namespace RamanujanPrimesDag.ReductionGate
open RamanujanPrimesDag.Specs
open scoped Classical

theorem reduction_gate_ok : ReductionGateSpec := by
  intro api hprefix doubling third n hn
  rcases le_or_gt n 4 with hsmall | hlarge
  · exact hprefix.1 n hn hsmall
  have hn₁ : 1 ≤ n := by omega
  let p := Nat.nth Nat.Prime (n-1)
  let q := Nat.nth Nat.Prime (3*n-1)
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp : 11 ≤ p := by
    have hpi : piNat 10 = 4 := by decide
    have h := (api.2 n 10 hn₁).1
    rw [hpi] at h
    exact Nat.succ_le_of_lt (h.mp hlarge)
  have hq : 41 ≤ q := by
    have hpi : piNat 40 = 12 := by decide
    have h := (api.2 (3*n) 40 (by omega)).1
    rw [hpi] at h
    exact Nat.succ_le_of_lt (h.mp (by omega))
  have hpi : piNat p = n := by
    have hlo : n ≤ piNat p := (api.2 n p hn₁).2.mpr le_rfl
    have hplt : p < Nat.nth Nat.Prime ((n+1)-1) := hmono (by omega)
    have hhi : piNat p < n+1 := (api.2 (n+1) p (by omega)).1.mpr hplt
    omega
  have hshort : shortPrimeCount (2*p) < n := by
    have hd : piNat (2*p) < 2 * piNat p := by
      by_cases hp₀ : p ≤ 599
      · exact hprefix.2.1 p hp hp₀
      · exact doubling p (by omega)
    have hsplit := api.1 (2*p)
    rw [show 2*p/2 = p by omega, hpi] at hsplit
    omega
  let enough (R : ℕ) := ∀ m : ℕ, R ≤ m → n ≤ shortPrimeCount m
  have hqenough : enough q := by
    intro m hm
    have hm₁ : 41 ≤ m := hq.trans hm
    have hcount := (api.2 (3*n) m (by omega)).2.mpr hm
    have hs : piNat m ≤ 3 * shortPrimeCount m := by
      by_cases hm₂ : m ≤ 1199
      · exact hprefix.2.2 m hm₁ hm₂
      · exact third m (by omega)
    omega
  have hex : ∃ R, enough R := ⟨q, hqenough⟩
  let R := Nat.find hex
  have hR : enough R := Nat.find_spec hex
  have hgt : 2*p < R := by
    by_contra h
    exact (not_le_of_gt hshort) (hR (2*p) (by omega))
  refine ⟨R, hR, ?_, hgt, Nat.find_min' hex hqenough⟩
  exact Nat.find_min hex (show R - 1 < R by omega)

#print axioms reduction_gate_ok
end RamanujanPrimesDag.ReductionGate

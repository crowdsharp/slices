import WolstenholmePrimesDag.Specs
import Mathlib.Data.Nat.Choose.Basic

open scoped Classical

namespace WolstenholmePrimesDag.HalfBinomialThirdWolstenholmeGate


theorem half_binom_wolstenholme_gate_ok : WolstenholmePrimesDag.Specs.HalfBinomialThirdWolstenholmeGateSpec := by

  rintro ⟨p,hp,hprime,hdiv⟩
  refine ⟨p,hp,hprime,?_⟩
  have h1 : (2*p-1)+1 = 2*p := by omega
  have h2 : (p-1)+1 = p := by omega
  have hchoose : Nat.choose (2*p) p = 2 * Nat.choose (2*p-1) (p-1) := by
    have h := Nat.choose_succ_succ' (2*p-1) (p-1)
    rw [h1,h2] at h
    have hSym := Nat.choose_symm_of_eq_add (show 2*p-1 = (p-1)+p by omega)
    rw [← hSym, ← two_mul] at h
    exact h
  rw [hchoose, show (2:ℕ) = 2*1 by decide, ← Nat.mul_sub_left_distrib]
  exact hdiv.trans (Nat.dvd_mul_left _ _)


end WolstenholmePrimesDag.HalfBinomialThirdWolstenholmeGate

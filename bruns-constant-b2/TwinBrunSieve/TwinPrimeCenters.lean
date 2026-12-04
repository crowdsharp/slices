import TwinBrunSieve.FiveRoughKernelSieveCore

/-! Generic reusable proofs extracted without changing declarations or proof bodies. -/
namespace TwinBrunSieve
open MeasureTheory
open scoped BigOperators
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def twinPrimeCenter (p : ℕ) : ℤ := ((p+1)/6 : ℕ)

theorem twinPrimeCenter_equations {p : ℕ} (hp : p.Prime) (hp2 : (p+2).Prime)
    (h3 : 3 < p) :
    6*twinPrimeCenter p-1 = (p : ℤ) ∧ 6*twinPrimeCenter p+1 = (p+2 : ℕ) := by
  have hm := twinPrime_mod_six hp hp2 h3
  have he : 6*((p+1)/6) = p+1 := by omega
  have he' : 6*(twinPrimeCenter p) = (p : ℤ)+1 := by
    unfold twinPrimeCenter
    exact_mod_cast he
  constructor <;> push_cast <;> omega

theorem prime_residue_ne_zero_below {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hlt : r < p) : (p : ZMod r) ≠ 0 := by
  intro hz
  have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd p r).mp hz
  have hh := hp.eq_one_or_self_of_dvd r hd
  have := hr.two_le
  omega

theorem twinPrimeCenter_sifted {Q : ℝ} {p : ℕ} (hp : p.Prime) (hp2 : (p+2).Prime)
    (h3 : 3 < p) (hQ : Q < (p : ℝ)) : modSixSifted Q (twinPrimeCenter p) := by
  intro r hr _ hrQ
  have hrp : r < p := by exact_mod_cast hrQ.trans_lt hQ
  have he := twinPrimeCenter_equations hp hp2 h3
  have hm := congrArg (fun n : ℤ => (n : ZMod r)) he.1
  have ha := congrArg (fun n : ℤ => (n : ZMod r)) he.2
  push_cast at hm ha
  rw [hm,ha]
  constructor
  · exact prime_residue_ne_zero_below hp hr hrp
  · simpa only [Nat.cast_add,Nat.cast_ofNat] using
      prime_residue_ne_zero_below hp2 hr (show r < p+2 by omega)

theorem twinPrimeCenters_card (s : Finset ℕ)
    (hp : ∀ p ∈ s, p.Prime ∧ (p+2).Prime ∧ 3 < p) :
    (s.image twinPrimeCenter).card = s.card := by
  apply Finset.card_image_iff.mpr
  intro p hps r hrs he
  have hep := (twinPrimeCenter_equations (hp p hps).1 (hp p hps).2.1 (hp p hps).2.2).1
  have her := (twinPrimeCenter_equations (hp r hrs).1 (hp r hrs).2.1 (hp r hrs).2.2).1
  rw [he] at hep
  exact_mod_cast hep.symm.trans her

end TwinBrunSieve

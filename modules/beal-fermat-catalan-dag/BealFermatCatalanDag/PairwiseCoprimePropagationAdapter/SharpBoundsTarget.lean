import BealFermatCatalanDag.Specs
import Mathlib.Data.Nat.Prime.Basic

namespace BealFermatCatalanDag.PairwiseCoprimePropagationAdapter

open Specs

theorem pairwise_coprime_beal_ok : PairwiseCoprimePropagationAdapterSpec := by
  intro A B C x y z hA hB hC hx hy hz he hg
  have noCommon {p : ℕ} (hp : p.Prime) (ha : p ∣ A) (hb : p ∣ B) (hc : p ∣ C) : False := by
    have hd := Nat.dvd_gcd (Nat.dvd_gcd ha hb) hc
    rw [hg] at hd
    exact hp.not_dvd_one hd
  refine ⟨?_, ?_, ?_⟩
  · by_contra hn
    obtain ⟨p, hp, ha, hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hc : p ∣ C ^ z := he ▸ Nat.dvd_add (dvd_pow ha (by omega)) (dvd_pow hb (by omega))
    exact noCommon hp ha hb (hp.dvd_of_dvd_pow hc)
  · by_contra hn
    obtain ⟨p, hp, ha, hc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hsum : p ∣ A ^ x + B ^ y := he.symm ▸ dvd_pow hc (by omega)
    have hb := (Nat.dvd_add_iff_right (dvd_pow ha (by omega : x ≠ 0))).2 hsum
    exact noCommon hp ha (hp.dvd_of_dvd_pow hb) hc
  · by_contra hn
    obtain ⟨p, hp, hb, hc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hsum : p ∣ A ^ x + B ^ y := he.symm ▸ dvd_pow hc (by omega)
    have ha := (Nat.dvd_add_iff_left (dvd_pow hb (by omega : y ≠ 0))).2 hsum
    exact noCommon hp (hp.dvd_of_dvd_pow ha) hb hc

#print axioms pairwise_coprime_beal_ok

end BealFermatCatalanDag.PairwiseCoprimePropagationAdapter

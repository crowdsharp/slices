import SophieGermainDag.Specs
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

open scoped Classical

namespace SophieGermainDag.EulerLagrangeMersenneDivisorWitness


theorem euler_lagrange_mersenne_ok : SophieGermainDag.Specs.EulerLagrangeMersenneDivisorWitnessSpec := by

  intro p hp hmod hsg
  let q := 2*p+1
  have hq : q.Prime := hsg.2
  have hq7 : q % 8 = 7 := by dsimp [q]; omega
  have hq2 : q ≠ 2 := by dsimp [q]; omega
  let _inst : Fact q.Prime := ⟨hq⟩
  have hs : legendreSym q 2 = 1 := by
    rw [legendreSym.at_two hq2, ZMod.χ₈_nat_eq_if_mod_eight]
    have hOdd : q%2 ≠ 0 := by omega
    simp [hq7,hOdd]
  have hexp : q/2=p := by dsimp [q]; omega
  have hpw := legendreSym.eq_pow (p := q) (2 : ℤ)
  rw [hs,hexp] at hpw
  have hz : (2 : ZMod q)^p = 1 := by simpa using hpw.symm
  have hres : (2^p : ℕ)%q = 1 := by
    have hCast : ((2^p : ℕ) : ZMod q) = 1 := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hz
    have hval := congrArg (fun z : ZMod q => z.val) hCast
    rw [ZMod.val_natCast,ZMod.val_one_eq_one_mod] at hval
    exact hval.trans (Nat.mod_eq_of_lt (by dsimp [q]; omega))
  change q ∣ 2^p-1
  refine ⟨(2^p)/q,?_⟩
  have h := Nat.mod_add_div (2^p) q
  rw [hres] at h
  omega


end SophieGermainDag.EulerLagrangeMersenneDivisorWitness

import SchinzelHypothesisDag.Specs
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.RingTheory.Int.Basic

open scoped Classical

namespace SchinzelHypothesisDag.ZeroAndSingleLinearDirichletSchinzelEliminator


theorem k0_k1_dirichlet_schinzel_ok : SchinzelHypothesisDag.Specs.ZeroAndSingleLinearDirichletSchinzelEliminatorSpec := by
  constructor
  · intro f N
    exact ⟨N, le_rfl, fun i => Fin.elim0 i⟩
  · intro f hdeg hl _ hfix N
    let a := (f 0).coeff 1
    let b := (f 0).coeff 0
    have ha : 0 < a := by
      have hcoeff : a = (f 0).leadingCoeff :=
        (congrArg (f 0).coeff hdeg).symm.trans Polynomial.coeff_natDegree
      exact hcoeff.symm ▸ hl
    have evalLinear (z : ℤ) : (f 0).eval z = a * z + b := by
      rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le]
      simp [a,b]
    let q := a.toNat
    have hq : (q : ℤ) = a := Int.toNat_of_nonneg ha.le
    have hqn : q ≠ 0 := by omega
    have hc : IsCoprime b (q : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      by_contra hn
      obtain ⟨p, hp, hpb, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      have hbz : (p : ℤ) ∣ b := Int.natCast_dvd.mpr hpb
      have haz : (p : ℤ) ∣ a := hq ▸ Int.natCast_dvd_natCast.mpr hpq
      obtain ⟨n, hn⟩ := hfix p hp
      exact hn (by rw [evalLinear]; exact dvd_add (dvd_mul_of_dvd_left haz _) hbz)
    obtain ⟨p, hpgt, hp, hm⟩ := Nat.forall_exists_prime_gt_and_zmodEq
      (q * N + b.natAbs) hqn hc
    obtain ⟨t, ht⟩ := hm.symm.dvd
    rw [hq] at ht
    have habs : b ≤ (b.natAbs : ℤ) := by rcases Int.natAbs_eq b with h | h <;> omega
    have hbig : a * (N : ℤ) + (b.natAbs : ℤ) < (p : ℤ) := by
      rw [← hq]
      exact_mod_cast hpgt
    have hNt : (N : ℤ) ≤ t := by
      by_contra! h
      have hlt := mul_lt_mul_of_pos_left h ha
      omega
    have htN : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
    refine ⟨t.toNat, by omega, fun i => ?_⟩
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi, evalLinear, htN, show a * t + b = (p : ℤ) by omega]
    exact ⟨by exact_mod_cast hp.pos, by simpa using hp⟩

end SchinzelHypothesisDag.ZeroAndSingleLinearDirichletSchinzelEliminator

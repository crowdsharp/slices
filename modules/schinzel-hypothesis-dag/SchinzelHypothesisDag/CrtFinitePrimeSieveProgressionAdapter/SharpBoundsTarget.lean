import SchinzelHypothesisDag.Specs
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace SchinzelHypothesisDag.CrtFinitePrimeSieveProgressionAdapter

open Specs

theorem crt_sieve_prog_schinzel_ok : CrtFinitePrimeSieveProgressionAdapterSpec := by
  classical
  intro k B f hlocal
  let T := (Finset.range (B + 1)).filter Nat.Prime
  have hprime {p : ℕ} (hp : p ∈ T) : Nat.Prime p := (Finset.mem_filter.mp hp).2
  let a (p : ℕ) := if hp : Nat.Prime p then Classical.choose (hlocal p hp) else 0
  have avoids (p : ℕ) (hp : Nat.Prime p) :
      ∀ i : Fin k, ¬ ((p : ℤ) ∣ (f i).eval (a p : ℤ)) := by
    simp only [a, dite_eq_left hp]
    exact Classical.choose_spec (hlocal p hp)
  have hnonzero : ∀ p ∈ T, p ≠ 0 := fun p hp => (hprime hp).ne_zero
  have hcoprime : Set.Pairwise (↑T : Set ℕ) (fun p q => Nat.Coprime p q) :=
    fun p hp q hq hpq => (Nat.coprime_primes (hprime hp) (hprime hq)).mpr hpq
  let r := Nat.chineseRemainderOfFinset a id T hnonzero hcoprime
  let M := ∏ p ∈ T, p
  have hM : 0 < M := Finset.prod_pos fun p hp => (hprime hp).pos
  refine ⟨M, r.val, hM, ?_⟩
  intro m p hp hpB i
  have ht : p ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpB), hp⟩
  have hpd : p ∣ M := Finset.dvd_prod_of_mem id ht
  have hzero : m * M ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hpd m)
  have hstep : r.val + m * M ≡ a p [MOD p] := by
    simpa only [id_eq, add_zero] using (r.property p ht).add hzero
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hstep
  let g := Int.castRingHom (ZMod p)
  let fz := (f i).map g
  have hinput : g (↑(r.val + m * M) : ℤ) = g (a p : ℤ) := by
    change ((↑(r.val + m * M) : ℤ) : ZMod p) = ((a p : ℤ) : ZMod p)
    simpa only [Int.cast_natCast] using hcast
  have heval : g ((f i).eval (↑(r.val + m * M) : ℤ)) = g ((f i).eval (a p : ℤ)) := by
    simpa only [fz, Polynomial.eval_map_apply] using congrArg fz.eval hinput
  intro hd
  exact avoids p hp i ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (heval.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd)))

#print axioms crt_sieve_prog_schinzel_ok

end SchinzelHypothesisDag.CrtFinitePrimeSieveProgressionAdapter

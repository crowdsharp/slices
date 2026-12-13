import RepunitPrimesDag.Specs
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace RepunitPrimesDag.Repunit19PrimeAndSub17CompositeWitness

/-
Copyright 2026 Steve Hubbard (GoldbachLean).
Adapted from entries/dudek2014/LeanLab/Verifications/PrattCertificates.lean at
93b86c05bb441be2ac0b3f06cc4c8624f8e8d0eb (Apache-2.0), isolating its two
elementary kernel lemmas and adding a batched checker.
-/

namespace Pratt
/-- Binary modular power with fuel. -/
def pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m else
      let h := pm fuel a (e / 2) m
      if e % 2 = 1 then h * h % m * a % m else h * h % m

theorem pm_cast : ∀ fuel a e m, e < 2 ^ fuel → ((pm fuel a e m : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  intro fuel
  induction fuel with
  | zero => intro a e m he; simp at he; subst he; simp [pm]
  | succ k ih =>
    intro a e m he
    simp only [pm]
    by_cases h0 : e = 0
    · subst h0; simp
    · rw [ite_eq_right h0]
      have hlt : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
      have IH := ih a (e / 2) m hlt
      have he2 : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      by_cases h1 : e % 2 = 1
      · rw [ite_eq_left h1]
        simp only [Nat.cast_mul, ZMod.natCast_mod, IH]
        conv_rhs => rw [he2, h1, pow_add, pow_mul, pow_one]
        ring
      · rw [ite_eq_right h1]
        have h1' : e % 2 = 0 := by omega
        simp only [Nat.cast_mul, ZMod.natCast_mod, IH]
        conv_rhs => rw [he2, h1', add_zero, pow_mul]
        ring

/-- Lucas' test with a listed factorization of `p - 1`. -/
theorem pratt (p a : ℕ) (L : List (ℕ × ℕ)) (hp : p < 2 ^ 64)
    (hprod : (L.map fun x => x.1 ^ x.2).prod = p - 1) (hprimes : ∀ x ∈ L, x.1.Prime)
    (hpow : pm 64 a (p - 1) p = 1 % p)
    (hnot : ∀ x ∈ L, pm 64 a ((p - 1) / x.1) p % p ≠ 1 % p) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← pm_cast 64 a (p - 1) p (by omega), hpow]
    simp
  · intro q hq hqd heq
    rw [← hprod] at hqd
    obtain ⟨y, hy, hyd⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp hqd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hqx : q = x.1 :=
      (Nat.prime_dvd_prime_iff_eq hq (hprimes x hx)).mp (hq.dvd_of_dvd_pow hyd)
    subst hqx
    apply hnot x hx
    have h2 : (p - 1) / x.1 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [← pm_cast 64 a _ p h2] at heq
    have := (ZMod.natCast_eq_natCast_iff' _ 1 p).mp (by rw [heq]; simp)
    simpa using this

end Pratt

set_option maxRecDepth 4096 in
private theorem certified333667 : Nat.Prime 333667 := by
  refine Pratt.pratt 333667 2 [(2, 1), (3, 3), (37, 1), (167, 1)]
    (by decide) (by decide) ?_ (by rfl) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem certified1111111111111111111 : Nat.Prime 1111111111111111111 := by
  refine Pratt.pratt 1111111111111111111 3 [(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (52579, 1), (333667, 1)]
    (by decide) (by decide) ?_ (by rfl) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certified333667 | norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem composite (n d : ℕ) (hlo : 1 < d) (hhi : d < n) (hd : d ∣ n) :
    ¬ Nat.Prime n :=
  fun hp => (Nat.prime_def_lt'.mp hp).2 d hlo hhi hd

theorem repunit19_prime_shard_ok : RepunitPrimesDag.Specs.Repunit19PrimeAndSub17CompositeWitnessSpec := by
  constructor
  · intro p hlo hhi
    interval_cases p
    · exact composite 111 3 (by decide) (by decide) (by decide)
    · exact composite 1111 11 (by decide) (by decide) (by decide)
    · exact composite 11111 41 (by decide) (by decide) (by decide)
    · exact composite 111111 3 (by decide) (by decide) (by decide)
    · exact composite 1111111 239 (by decide) (by decide) (by decide)
    · exact composite 11111111 11 (by decide) (by decide) (by decide)
    · exact composite 111111111 3 (by decide) (by decide) (by decide)
    · exact composite 1111111111 11 (by decide) (by decide) (by decide)
    · exact composite 11111111111 21649 (by decide) (by decide) (by decide)
    · exact composite 111111111111 3 (by decide) (by decide) (by decide)
    · exact composite 1111111111111 79 (by decide) (by decide) (by decide)
    · exact composite 11111111111111 11 (by decide) (by decide) (by decide)
    · exact composite 111111111111111 3 (by decide) (by decide) (by decide)
    · exact composite 1111111111111111 11 (by decide) (by decide) (by decide)
    · exact composite 11111111111111111 2071723 (by decide) (by decide) (by decide)
  · exact certified1111111111111111111

end RepunitPrimesDag.Repunit19PrimeAndSub17CompositeWitness

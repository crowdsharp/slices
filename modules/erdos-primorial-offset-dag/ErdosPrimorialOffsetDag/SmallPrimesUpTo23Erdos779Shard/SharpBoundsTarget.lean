import ErdosPrimorialOffsetDag.Specs
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace ErdosPrimorialOffsetDag.SmallPrimesUpTo23Erdos779Shard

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

open ErdosPrimorialOffsetDag.Specs

private theorem prime510529 : Nat.Prime 510529 := by
  refine Pratt.pratt 510529 11 [(2, 6), (3, 1), (2659, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide

private theorem prime9699713 : Nat.Prime 9699713 := by
  refine Pratt.pratt 9699713 5 [(2, 7), (11, 1), (83, 2)] (by decide) (by decide) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide

private theorem prime223092907 : Nat.Prime 223092907 := by
  refine Pratt.pratt 223092907 2 [(2, 1), (3, 1), (37, 1), (263, 1), (3821, 1)] (by decide) (by decide) ?_ (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem witness3 :
    ∃ q : ℕ, Nat.Prime q ∧ 3 < q ∧ q < primorialUpTo 3 ∧
      Nat.Prime (primorialUpTo 3 + q) := by
  have h : primorialUpTo 3 = 6 := by decide
  refine ⟨5, by norm_num, by decide, ?_, ?_⟩
  · rw [h]
    decide
  · rw [h]
    norm_num

private theorem witness5 :
    ∃ q : ℕ, Nat.Prime q ∧ 5 < q ∧ q < primorialUpTo 5 ∧
      Nat.Prime (primorialUpTo 5 + q) := by
  have h : primorialUpTo 5 = 30 := by decide
  refine ⟨7, by norm_num, by decide, ?_, ?_⟩
  · rw [h]
    decide
  · rw [h]
    norm_num

private theorem witness7 :
    ∃ q : ℕ, Nat.Prime q ∧ 7 < q ∧ q < primorialUpTo 7 ∧
      Nat.Prime (primorialUpTo 7 + q) := by
  have h : primorialUpTo 7 = 210 := by decide
  refine ⟨13, by norm_num, by decide, ?_, ?_⟩
  · rw [h]
    decide
  · rw [h]
    norm_num

private theorem witness11 :
    ∃ q : ℕ, Nat.Prime q ∧ 11 < q ∧ q < primorialUpTo 11 ∧
      Nat.Prime (primorialUpTo 11 + q) := by
  have h : primorialUpTo 11 = 2310 := by decide
  refine ⟨23, by norm_num, by decide, ?_, ?_⟩
  · rw [h]
    decide
  · rw [h]
    norm_num

private theorem witness13 :
    ∃ q : ℕ, Nat.Prime q ∧ 13 < q ∧ q < primorialUpTo 13 ∧
      Nat.Prime (primorialUpTo 13 + q) := by
  have h : primorialUpTo 13 = 30030 := by decide
  refine ⟨17, by norm_num, by decide, ?_, ?_⟩
  · rw [h]
    decide
  · rw [h]
    norm_num

private theorem witness17 :
    ∃ q : ℕ, Nat.Prime q ∧ 17 < q ∧ q < primorialUpTo 17 ∧
      Nat.Prime (primorialUpTo 17 + q) := by
  have h : primorialUpTo 17 = 510510 := by decide
  refine ⟨19, by norm_num, by decide, ?_, ?_⟩
  · rw [h]
    decide
  · rw [h]
    exact prime510529

private theorem witness19 :
    ∃ q : ℕ, Nat.Prime q ∧ 19 < q ∧ q < primorialUpTo 19 ∧
      Nat.Prime (primorialUpTo 19 + q) := by
  have h : primorialUpTo 19 = 9699690 := by decide
  refine ⟨23, by norm_num, by decide, ?_, ?_⟩
  · rw [h]
    decide
  · rw [h]
    exact prime9699713

private theorem witness23 :
    ∃ q : ℕ, Nat.Prime q ∧ 23 < q ∧ q < primorialUpTo 23 ∧
      Nat.Prime (primorialUpTo 23 + q) := by
  have h : primorialUpTo 23 = 223092870 := by decide
  refine ⟨37, by norm_num, by decide, ?_, ?_⟩
  · rw [h]
    decide
  · rw [h]
    exact prime223092907

theorem primes_le23_erdos779_ok : ErdosPrimorialOffsetDag.Specs.SmallPrimesUpTo23Erdos779ShardSpec := by
  intro p hp hmin hmax
  have hpList : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
    interval_cases p <;> norm_num at *
  rcases hpList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness3
  · exact witness5
  · exact witness7
  · exact witness11
  · exact witness13
  · exact witness17
  · exact witness19
  · exact witness23

end ErdosPrimorialOffsetDag.SmallPrimesUpTo23Erdos779Shard

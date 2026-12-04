import TwinBrunSieve.SquarefreeSieve
import TwinBrunSieve.FiveRoughPrimePowers

/-! Actual prime-factor CRT data for every squarefree five-rough modulus.
The empty prime-factor product retains the modulus-one contribution. -/
namespace TwinBrunSieve
open scoped BigOperators

instance primeFactor_prime (q : ℕ) (p : q.primeFactors) : Fact (p.val.Prime) :=
  ⟨Nat.prime_of_mem_primeFactors p.property⟩

theorem primeFactor_pairwise_coprime (q : ℕ) :
    Pairwise (fun p r : q.primeFactors => Nat.Coprime p.val r.val) := by
  intro p r hpr
  exact (Nat.coprime_primes (Fact.out) (Fact.out)).mpr
    (fun h => hpr (Subtype.ext h))

theorem squarefree_primeFactor_product {q : ℕ} (hq : Squarefree q) :
    (∏ p : q.primeFactors, p.val) = q := by
  rw [Finset.prod_coe_sort q.primeFactors (fun p : ℕ => p)]
  exact Nat.prod_primeFactors_of_squarefree hq

noncomputable def primeFactorCRT (q : ℕ) (hq : Squarefree q) :
    ZMod q ≃+* ∀ p : q.primeFactors, ZMod p.val :=
  (ZMod.ringEquivCongr (squarefree_primeFactor_product hq).symm).trans
    (ZMod.prodEquivPi (fun p : q.primeFactors => p.val) (primeFactor_pairwise_coprime q))

theorem primeFactorCRT_intCast (q : ℕ) (hq : Squarefree q) (n : ℤ)
    (p : q.primeFactors) : primeFactorCRT q hq (n : ZMod q) p = (n : ZMod p.val) := by
  simp

theorem fiveRough_primeFactor_ge_five {q : ℕ} (hq : Nat.Coprime q 6)
    (p : q.primeFactors) : 5 ≤ p.val := by
  have hp : p.val.Prime := Fact.out
  have hd := Nat.dvd_of_mem_primeFactors p.property
  have h23 := (coprime_six_iff q).mp hq
  have hp2 : p.val ≠ 2 := by intro he; exact h23.1 (he ▸ hd)
  have hp3 : p.val ≠ 3 := by intro he; exact h23.2 (he ▸ hd)
  have := hp.two_le
  have hp4 : p.val ≠ 4 := by intro he; norm_num [he] at hp
  omega

noncomputable def primeFactorModSixSet (q : ℕ) [NeZero q] (hq : Squarefree q) :
    Finset (ZMod q) :=
  crtFourierSet (primeFactorCRT q hq) (fun p : q.primeFactors => modSixFourierAllowed p.val)

theorem mem_primeFactorModSixSet {q : ℕ} [NeZero q] (hq : Squarefree q)
    (hc : Nat.Coprime q 6) (n : ℤ) :
    (n : ZMod q) ∈ primeFactorModSixSet q hq ↔
      ∀ p : q.primeFactors,
        (6*(n : ZMod p.val)-1 ≠ 0 ∧ 6*(n : ZMod p.val)+1 ≠ 0) := by
  rw [primeFactorModSixSet,mem_crtFourierSet]
  simp only [primeFactorCRT_intCast,mem_modSixFourierAllowed (fiveRough_primeFactor_ge_five hc _)]

theorem primeFactorModSixSet_nonempty {q : ℕ} [NeZero q] (hq : Squarefree q)
    (hc : Nat.Coprime q 6) : (primeFactorModSixSet q hq).Nonempty := by
  apply crtFourierSet_nonempty
  intro p
  exact modSixFourierAllowed_nonempty (fiveRough_primeFactor_ge_five hc p)

theorem fiveRoughSieve_real_primeFactor_product {q : ℕ} (hq : Squarefree q)
    (hc : Nat.Coprime q 6) :
    (fiveRoughSieve q : ℝ) = ∏ p : q.primeFactors, (2/((p.val : ℝ)-2)) := by
  rw [fiveRoughSieve_apply,if_pos ⟨hq,hc⟩,Finset.prod_coe_sort q.primeFactors
    (fun p : ℕ => (2/((p : ℝ)-2)))]
  push_cast
  rfl

theorem fiveRoughSieve_density_product {q : ℕ} (hq : Squarefree q)
    (hc : Nat.Coprime q 6) :
    (∏ p : q.primeFactors,
      ((p.val : ℝ)/((modSixFourierAllowed p.val).card : ℝ)-1)) = (fiveRoughSieve q : ℝ) := by
  rw [fiveRoughSieve_real_primeFactor_product hq hc]
  apply Finset.prod_congr rfl
  intro p _
  exact modSixFourier_factor (fiveRough_primeFactor_ge_five hc p)

end TwinBrunSieve

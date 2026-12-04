import JacobsthalFormal.Deletion
import Mathlib.Data.Nat.Squarefree
import JacobsthalLean.CountLemmas

namespace JacobsthalFormal

open JacobsthalLean

theorem intervalCount_succ (Q : ℕ) (a : ℤ) (n : ℕ) :
    intervalCount Q a (a + (n + 1 : ℕ)) = intervalCount Q a (a + n) +
      if intCoprime (a + (n + 1 : ℕ)) Q then 1 else 0 := by
  have hi : Finset.Ioc a (a + (n + 1 : ℕ)) =
      insert (a + (n + 1 : ℕ)) (Finset.Ioc a (a + n)) := by
    ext z
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  have hn : a + (n + 1 : ℕ) ∉ (Finset.Ioc a (a + n)).filter
      (fun z : ℤ => Nat.Coprime z.natAbs Q) := by
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    omega
  unfold intervalCount survivors
  rw [hi, Finset.filter_insert]
  by_cases hc : Nat.Coprime (a + (n + 1 : ℕ)).natAbs Q
  · rw [if_pos hc, Finset.card_insert_of_not_mem hn]
    have hb : intCoprime (a + (n + 1 : ℕ)) Q = true := by
      simpa only [intCoprime, beq_iff_eq] using hc
    rw [hb]
    simp only [ite_true]
  · rw [if_neg hc]
    have hb : intCoprime (a + (n + 1 : ℕ)) Q = false := by
      simpa [intCoprime, Nat.Coprime] using hc
    rw [hb]
    simp

/-- The finite-set mathematics and executable recursive count are equal on every input. -/
theorem coprimeCount_eq_intervalCount (Q : ℕ) (a : ℤ) (n : ℕ) :
    coprimeCount Q a n = intervalCount Q a (a + n) := by
  induction n with
  | zero => simp [coprimeCount_zero, intervalCount, survivors]
  | succ n ih =>
    rw [coprimeCount_succ, intervalCount_succ, ih]
    rfl

/-- The paper's complete local deletion identity for the *executable* counter,
    valid for every integer starting point and every natural window length. -/
theorem coprimeCount_prime_deletion (p D : ℕ) (hp : Nat.Prime p)
    (hcop : Nat.Coprime p D) (a : ℤ) (n : ℕ) :
    coprimeCount (p * D) a n = coprimeCount D a n -
      coprimeCount D (a / p) (((a + n) / p - a / p).toNat) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hle : a / (p : ℤ) ≤ (a + n) / p := Int.ediv_le_ediv hpz (by omega)
  have hd : 0 ≤ (a + n) / (p : ℤ) - a / p := by omega
  have he : a / (p : ℤ) + (((a + n) / p - a / p).toNat : ℤ) = (a + n) / p := by
    rw [Int.toNat_of_nonneg hd]
    omega
  rw [coprimeCount_eq_intervalCount, coprimeCount_eq_intervalCount,
    coprimeCount_eq_intervalCount, he]
  exact prime_deletion_sub p D hp hcop a (a + n)

/-- Exactly the squarefree-divisor formulation used in the paper. -/
theorem coprimeCount_delete_divisor (Q p : ℕ) (hp : Nat.Prime p)
    (hs : Squarefree Q) (hd : p ∣ Q) (a : ℤ) (n : ℕ) :
    coprimeCount Q a n = coprimeCount (Q / p) a n -
      coprimeCount (Q / p) (a / p) (((a + n) / p - a / p).toNat) := by
  have he : p * (Q / p) = Q := Nat.mul_div_cancel' hd
  have hs' : Squarefree (p * (Q / p)) := by rwa [he]
  have hc : Nat.Coprime p (Q / p) := Nat.coprime_of_squarefree_mul hs'
  simpa only [he] using coprimeCount_prime_deletion p (Q / p) hp hc a n

#print axioms coprimeCount_prime_deletion
#print axioms coprimeCount_delete_divisor

end JacobsthalFormal

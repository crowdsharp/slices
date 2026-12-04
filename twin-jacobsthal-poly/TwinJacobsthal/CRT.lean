import TwinJacobsthal.Basic
import Mathlib.Data.Nat.ChineseRemainder

/-! The simultaneous CRT lifting used in Proposition 2.1(1).
The modulus list may include 2; imposing equal classes there preserves parity.
-/
namespace TwinJacobsthal

/-- Two independent residue assignments can be lifted simultaneously, and
agreement at the prime 2 gives an even difference. The minus signs match
forbidden classes for translates a+q and b+q. -/
theorem paired_crt_lift (ps : List ℕ) (hc : ps.Pairwise Nat.Coprime)
    (h2 : 2 ∈ ps) (u v : ℕ → ℕ) (huv : u 2 % 2 = v 2 % 2) :
    ∃ a b : ℤ, a % 2 = b % 2 ∧
      (∀ p ∈ ps, (-a) % p = (u p : ℤ) % p) ∧
      (∀ p ∈ ps, (-b) % p = (v p : ℤ) % p) := by
  let A := Nat.chineseRemainderOfList u (fun p => p) ps hc
  let B := Nat.chineseRemainderOfList v (fun p => p) ps hc
  have hA (p : ℕ) (hp : p ∈ ps) : (A.val : ℤ) % p = (u p : ℤ) % p := by
    exact_mod_cast A.property p hp
  have hB (p : ℕ) (hp : p ∈ ps) : (B.val : ℤ) % p = (v p : ℤ) % p := by
    exact_mod_cast B.property p hp
  have hAB : A.val % 2 = B.val % 2 :=
    (A.property 2 h2).trans (huv.trans (B.property 2 h2).symm)
  have hAB' : (A.val : ℤ) % 2 = (B.val : ℤ) % 2 := by exact_mod_cast hAB
  refine ⟨-(A.val : ℤ), -(B.val : ℤ), by omega, ?_, ?_⟩
  · intro p hp; simpa using hA p hp
  · intro p hp; simpa using hB p hp

/-- Every residue modulo a positive modulus is represented by a nonnegative
integer. This is the normalization needed before applying the CRT. -/
theorem residue_toNat (x : ℤ) {p : ℕ} (hp : 0 < p) :
    (((x % p).toNat : ℕ) : ℤ) = x % p :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (Nat.ne_of_gt hp)))

end TwinJacobsthal

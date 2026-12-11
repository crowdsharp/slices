import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Certified count `≥ K` of base-3 Wieferich (Mirimanoff) primes `p` satisfying `p² ∣ (3^{p-1} - 1)`. -/
def target_pred (K : ℝ) : Prop :=
  ∃ S : Finset ℕ, K ≤ (S.card : ℝ) ∧
    ∀ p ∈ S, Nat.Prime p ∧ 3 < p ∧ p ^ 2 ∣ (3 ^ (p - 1) - 1)

end SharpBounds

namespace SharpBounds
private theorem dvdOfThreeResidue {e m : ℕ} (hm : 1 < m)
    (h : 3^e % m = 1) : m ∣ 3^e-1 := by
  apply (Nat.modEq_iff_dvd' (Nat.pow_pos (by decide : 0 < 3))).mp
  show 1 % m = 3^e % m
  rw [Nat.mod_eq_of_lt hm, h]

-- Fuel-based exponentiation from accepted CrowdSharp record #47473.
/-- Square-and-multiply with explicit fuel for kernel reduction. -/
private def powModFuel (b e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 => if e = 0 then 1 % m else
    let r := powModFuel (b * b % m) (e / 2) m k
    if e % 2 = 1 then r * b % m else r

private theorem powModFuel_eq (b e m k : ℕ) (he : e < 2 ^ k) :
    powModFuel b e m k = Nat.powMod b e m := by
  induction k generalizing b e with
  | zero =>
    have hzero : e = 0 := by simpa using he
    subst e
    exact (Nat.powMod_zero b m).symm
  | succ k ih =>
    have hhalf : e / 2 < 2 ^ k := by
      rw [Nat.pow_succ] at he
      omega
    rw [powModFuel, Nat.powMod]
    split
    · rfl
    · rw [ih _ _ hhalf]

private theorem powModFuel_sound {b e m k r : ℕ} (he : e < 2 ^ k)
    (checked : powModFuel b e m k = r) : b ^ e % m = r :=
  (Nat.powMod_def b e m).symm.trans ((powModFuel_eq b e m k he).symm.trans checked)

private theorem largeWitness : (3 : ℕ) ^ 1006002 % 1012042036009 = 1 :=
  powModFuel_sound (b := 3) (e := 1006002) (m := 1012042036009) (k := 20) (by decide) rfl

set_option maxHeartbeats 1200000 in
theorem target_bound : target_pred (2 : ℝ) := by
  refine ⟨{11,1006003}, by norm_num, ?_⟩
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact ⟨by norm_num,by norm_num,by decide +kernel⟩
  · refine ⟨by norm_num,by norm_num,?_⟩
    rw [show 1006003^2 = (1012042036009:ℕ) by decide, show 1006003-1 = (1006002:ℕ) by decide]
    exact @dvdOfThreeResidue 1006002 1012042036009 (by decide) largeWitness

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

import Pass71Mask

namespace TwinBrunSieve.Certificate71.Direct
open TwinBrunSieve.Certificate71

/-- No integer between two and p-1 divides p. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → p % d ≠ 0

noncomputable def pi : Nat → Nat
  | 0 => 0
  | n+1 => by classical exact pi n + if IsPrime (n+1) then 1 else 0

theorem prime_allowance {p : Nat} (hp : IsPrime p) (d : Nat) : allowance p d = 1 := by
  unfold allowance
  split
  next h => exact False.elim ((hp.2 d h.1 h.2.1) h.2.2)
  next => rfl

theorem mask_pi {n : Nat} (hn : 3 ≤ n) (ho : n%2=1) (k t : Nat) :
    pi (n+2*k) ≤ pi n + maskCount n k t := by
  classical
  induction k generalizing t with
  | zero => simp [maskCount]
  | succ k ih =>
    let r := n+2*k
    have even : ¬ IsPrime (r+1) := by
      intro h
      exact h.2 2 (by decide) (by dsimp [r]; omega) (by dsimp [r]; omega)
    have h := ih (t/2048)
    change pi (r+1+1) ≤ _
    simp only [pi,if_neg even,Nat.add_zero,maskCount]
    change pi r + (if IsPrime (r+1+1) then 1 else 0) ≤
      pi n + (maskCount n k (t/2048) + allowance (r+1+1) (t%2048))
    by_cases hp : IsPrime (r+1+1)
    · rw [if_pos hp,prime_allowance hp]; dsimp [r] at *; omega
    · rw [if_neg hp]; dsimp [r] at *; omega

end TwinBrunSieve.Certificate71.Direct

import Pass71Direct

namespace TwinBrunSieve.Certificate71.Direct

def walk (n : Nat) : List (Nat × Nat) → Nat × Nat
  | [] => (n,0)
  | (k,t)::rest =>
    let r := walk (n+2*k) rest
    (r.1, maskCount n k t + r.2)

theorem walk_upper {n : Nat} (hn : 3 ≤ n) (ho : n%2=1) (cs : List (Nat × Nat)) :
    pi (walk n cs).1 ≤ pi n + (walk n cs).2 := by
  induction cs generalizing n with
  | nil => exact Nat.le_refl _
  | cons c rest ih =>
    obtain ⟨k,t⟩ := c
    have h := mask_pi hn ho k t
    have hs := ih (n:=n+2*k) (by omega) (by omega)
    change pi (walk (n+2*k) rest).1 ≤ pi n + (maskCount n k t + (walk (n+2*k) rest).2)
    omega

theorem of_walk {n b c : Nat} {cs : List (Nat × Nat)} (hn : 3 ≤ n) (ho : n%2=1)
    (h : walk n cs = (b,c)) : pi b ≤ pi n+c := by
  have H := walk_upper hn ho cs
  rw [h] at H
  exact H

end TwinBrunSieve.Certificate71.Direct

import Pass90SmallPacked

namespace TwinBrunSieve.Certificate90SmallPure
def part (i a : Nat) : Nat → Int
  | 0 => 0
  | j+1 => part i a j+score i (a+j)
theorem sum_part (i a n : Nat) : sum i (a+n)=sum i a+part i a n := by
  induction n with
  | zero => simp [part]
  | succ n ih =>
    change sum i (a+n)+score i (a+n)=sum i a+(part i a n+score i (a+n))
    rw [ih,Int.add_assoc]
theorem sum_step {i a n : Nat} {u v : Int} (hp : sum i a=u) (hq : part i a n=v) : sum i (a+n)=u+v := by
  rw [sum_part,hp,hq]
end TwinBrunSieve.Certificate90SmallPure

import Pass71Walk

namespace TwinBrunSieve.Certificate71.Direct
theorem walk_cons {a k t b v w : Nat} {cs : List (Nat × Nat)}
    (h : maskCount a k t = v) (h' : walk (a+2*k) cs = (b,w)) :
    walk a ((k,t)::cs) = (b,v+w) := by simp only [walk,h,h']
theorem walk_nil (a : Nat) : walk a [] = (a,0) := rfl
end TwinBrunSieve.Certificate71.Direct

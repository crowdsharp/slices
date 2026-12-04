import Pass104.Numeric

namespace Subcubic.Pass104.Packed
open Pass99 Numeric

/-- Eight fixed-width records per integer. All decoding is performed in the kernel. -/
def value (blocks : Array ℕ) (j start width : ℕ) : ℕ :=
  ((blocks.getD (j/8) 0) >>> (224*(j%8)+start)) % (2^width)

def table (a step k : ℚ) (blocks : Array ℕ) : Table where
  a := a
  step := step
  k := k
  den j := (value blocks j 0 30 : ℚ)/1000000000
  w j := (value blocks j 30 34 : ℚ)/1000000000
  pot j := (value blocks j 64 40 : ℚ)/100000000000

def mode (blocks : Array ℕ) (j : ℕ) : Mode :=
  let get := value blocks j
  let k := get 107 8
  let scale : Fin 3 := Fin.ofNat' 3 (get 115 2)
  match get 104 3 with
  | 0 => .wheel k (Fin.ofNat' 129 (get 117 8))
  | 1 => .low ⟨scale,k,(get 117 12 : ℚ)/1000,(get 129 10 : ℚ)/1000⟩
  | _ => .high ⟨(get 117 32 : ℚ)/(get 149 32 : ℚ),(get 181 30 : ℚ)/100000000,k,scale⟩

end Subcubic.Pass104.Packed

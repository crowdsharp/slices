namespace JacobsthalLean

/-- Euclidean-floor integer coprimality check `gcd(|x|, m) == 1`. -/
def intCoprime (x : Int) (m : Nat) : Bool :=
  Nat.gcd x.natAbs m == 1

/-- Exact count of integers in `(a, a + n]` coprime to `Q`:
    `C_Q(a, n) = |{ m in (a, a + n] : gcd(m, Q) = 1 }|`. -/
def coprimeCountAux (Q : Nat) (a : Int) (k acc : Nat) : Nat :=
  match k with
  | 0 => acc
  | k' + 1 =>
    let m : Int := a + Int.ofNat (k' + 1)
    let hit := if intCoprime m Q then 1 else 0
    coprimeCountAux Q a k' (acc + hit)

def coprimeCount (Q : Nat) (a : Int) (n : Nat) : Nat :=
  coprimeCountAux Q a n 0

/-- `IsJacobsthalBound m G` holds iff every block `(A, A + G]` of `G` consecutive
    integers contains at least one integer coprime to `m`, so `j(m) <= G`. -/
def IsJacobsthalBound (m G : Nat) : Prop :=
  1 <= G ∧ ∀ A : Int, 1 <= coprimeCount m A G


end JacobsthalLean

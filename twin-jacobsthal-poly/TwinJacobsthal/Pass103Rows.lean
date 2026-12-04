import TwinJacobsthal.Pass102J0Mesh

namespace TwinJacobsthal.Pass102.J0Mesh

theorem initial_row {i : Nat} (h : i ≤ grid) :
    lower i = cLower*i^2/grid^2 ∧ upper i = ceilDiv (cUpper*i^2) (grid^2) ∧
    stateLo i = cLower ∧ stateHi i = cUpper := by
  have r := all_rows i (Nat.le_trans h (by decide))
  by_cases bad : lower i > upper i
  · simp [Id.run,rowOK,bad] at r
  · simpa [Id.run,rowOK,bad,h,Bool.and_eq_true,and_assoc] using r

def lossHi (k : Nat) := ceilDiv (2*grid^3*upper (k+1-grid)) (k^3*grid)
def lossLo (k : Nat) := (2*grid^3*lower (k-grid))/((k+1)^3*grid)

theorem advanced_row {k : Nat} (h : grid ≤ k) (hk : k+1 ≤ 10240) :
    lossHi k ≤ stateLo k ∧ lossLo k ≤ stateHi k ∧
    stateLo (k+1) = stateLo k-lossHi k ∧ stateHi (k+1) = stateHi k-lossLo k ∧
    lower (k+1) = max (lower k) (stateLo (k+1)*(k+1)^2/grid^2) ∧
    upper (k+1) = max (upper k) (ceilDiv (stateHi (k+1)*(k+1)^2) (grid^2)) := by
  have r := all_rows (k+1) hk
  have h' : ¬k+1 ≤ grid := by omega
  by_cases bad : lower (k+1) > upper (k+1)
  · simp [Id.run,rowOK,bad] at r
  · simpa [Id.run,rowOK,bad,h',lossHi,lossLo,Bool.and_eq_true,and_assoc] using r

theorem ceil_bound (a b : Nat) (hb : 0 < b) : a ≤ ceilDiv a b*b := by
  let q := (a+b-1)/b
  have ht : (a+b-1)/b < q+1 := Nat.lt_succ_self _
  have hh := (Nat.div_lt_iff_lt_mul hb).mp ht
  rw [Nat.add_mul, Nat.one_mul] at hh
  change a ≤ q*b
  omega

end TwinJacobsthal.Pass102.J0Mesh

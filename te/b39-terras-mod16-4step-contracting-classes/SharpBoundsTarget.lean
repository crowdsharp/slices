import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum
namespace SharpBounds

/-- Count of 4-Step Syracuse Contracting Residue Classes r (mod 16) With ≤ 2 Odd Steps: ≥ C (`|{0 <= r < 16 : T_short^[4](16*100 + r) < 16*100 + r}| >= C  (exact count = C(4,0)+C(4,1)+C(4,2) = 11)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.range 16).filter (fun r => (Nat.iterate (fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2) 4 (1600 + r)) < 1600 + r)).card : ℕ) : ℝ)

end SharpBounds
namespace SharpBounds
private def step (n : ℕ) := if n % 2 = 0 then n / 2 else 3*n+1
private def orbit (n k : ℕ) := Nat.iterate step k n
private theorem orbit_succ (n k : ℕ) : orbit n (k+1) = step (orbit n k) :=
  Function.iterate_succ_apply' step k n
theorem target_bound : target_pred 11 := by
  unfold target_pred
  exact_mod_cast (show 11 ≤ ((Finset.range 16).filter (fun r => (Nat.iterate (fun x => if x % 2 = 0 then x / 2 else (3*x+1)/2) 4 (1600+r)) < 1600+r)).card by decide)
end SharpBounds
#print axioms SharpBounds.target_bound

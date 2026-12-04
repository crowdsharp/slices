import JacobsthalLean.NatInterval
import Mathlib.Data.Nat.Prime.Defs

/-! Exact integer evaluator definitions for the sharp logarithm and weighted
prime blocks. The separate certificate and soundness modules establish their
computational results and real analytic interpretation. -/
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 300000
namespace JacobsthalFormal
open JacobsthalLean

def logSmallRatio (a : NIV) : Option NIV := do
  if a.lo < ivScale ∨ 32 * ivScale < 25 * a.hi then none else do
  let num ← NIV.subChecked a (NIV.ofNat 1)
  let w ← NIV.divChecked num (NIV.add a (NIV.ofNat 1))
  let ser ← NIV.artanhLoop (NIV.mul w w) 1 9 w w
  pure ⟨2 * ser.lo, 2 * ser.hi + 1⟩

def sharpLogFiveFourths : NIV := ⟨223143551314209748, 223143551314209769⟩
def sharpLogThirtyTwoTwentyFifths : NIV := ⟨246860077931525790, 246860077931525811⟩
def sharpLogEightFifths : NIV := NIV.add sharpLogFiveFourths sharpLogThirtyTwoTwentyFifths
def sharpLogTwo : NIV := NIV.add sharpLogEightFifths sharpLogFiveFourths

def findLog2Shift (n : Nat) : Nat → Nat → Nat
  | 0, e => e
  | fuel + 1, e => if n ≤ 2 * (2 ^ e) then e else findLog2Shift n fuel (e + 1)

def sharpLogPosNat (n : ℕ) : Option NIV := do
  let e := findLog2Shift n 24 0
  let p2 := 2 ^ e
  if n < p2 ∨ 2 * p2 < n then none else
  if 4 * n ≤ 5 * p2 then do
    let r ← NIV.frac n p2
    let lr ← logSmallRatio r
    pure (NIV.add (NIV.mul (NIV.ofNat e) sharpLogTwo) lr)
  else if 5 * n ≤ 8 * p2 then do
    let r ← NIV.frac (4 * n) (5 * p2)
    let lr ← logSmallRatio r
    pure (NIV.add (NIV.add (NIV.mul (NIV.ofNat e) sharpLogTwo) sharpLogFiveFourths) lr)
  else do
    let r ← NIV.frac (5 * n) (8 * p2)
    let lr ← logSmallRatio r
    pure (NIV.add (NIV.add (NIV.mul (NIV.ofNat e) sharpLogTwo) sharpLogEightFifths) lr)

end JacobsthalFormal

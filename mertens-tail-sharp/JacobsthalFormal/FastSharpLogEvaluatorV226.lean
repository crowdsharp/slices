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
def sharpLogTenNinths : NIV := ⟨105360515657826294, 105360515657826317⟩
def sharpLogSixFifths : NIV := ⟨182321556793954618, 182321556793954639⟩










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


/-- Single weighted prime correction term evaluated to 17 digits in the kernel. -/
def mertensWeightedTermEval (p : ℕ) : Option NIV :=
  if p.Prime then do
    let lp ← sharpLogPosNat p
    NIV.divChecked lp (NIV.ofNat (p * (p - 1)))
  else some (NIV.ofNat 0)

def mertensWeightedBlockEval (start : ℕ) : ℕ → Option NIV
  | 0 => some (NIV.ofNat 0)
  | n + 1 => do
    let a ← mertensWeightedBlockEval start n
    let b ← mertensWeightedTermEval (start + n)
    pure (NIV.add a b)

def mwBlock0 : NIV := ⟨753468745336327620, 753468745336327787⟩
def mwBlock1 : NIV := ⟨933408988297129, 933408988297204⟩
def mwBlock2 : NIV := ⟨318849645622233, 318849645622303⟩
def mwBlock3 : NIV := ⟨160684693378970, 160684693379037⟩
def mwPrefix2048 : NIV := NIV.add (NIV.add (NIV.add mwBlock0 mwBlock1) mwBlock2) mwBlock3
def sharpLog2047 : NIV := ⟨7624130585661289270, 7624130585661289963⟩







end JacobsthalFormal

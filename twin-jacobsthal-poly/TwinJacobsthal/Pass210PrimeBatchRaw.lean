import Mathlib.Data.Nat.Factorial.Basic

namespace TwinJacobsthal.Pass210

/-- The count, endpoint, and positive gaps of one list of prime candidates.
The first gap is relative to one less than the lower endpoint. -/
structure PrimeBatch where
  stop : ℕ
  size : ℕ
  gaps : ℕ

noncomputable def batchScan : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, _ => (a,1)
  | n+1, a, gaps =>
      let p := a + gaps % 256 + 1
      let rest := batchScan n p (gaps >>> 8)
      (rest.1,p*rest.2)

noncomputable def checkPrimeBatch (lo limit : ℕ) (batch : PrimeBatch) : Bool :=
  let endpoint := batchScan batch.size (lo-1) batch.gaps
  decide (lo<batch.stop ∧ batch.stop≤limit^2 ∧ endpoint.1<batch.stop ∧
    Nat.gcd endpoint.2 limit.factorial = 1)

noncomputable def checkPrimeBatches (hi limit : ℕ) : ℕ → List PrimeBatch → Bool
  | lo, [] => decide (lo≤hi)
  | lo, batch::rest =>
      checkPrimeBatch lo limit batch && checkPrimeBatches hi limit batch.stop rest

noncomputable def batchesSize : List PrimeBatch → ℕ
  | [] => 0
  | batch::rest => batch.size + batchesSize rest

end TwinJacobsthal.Pass210

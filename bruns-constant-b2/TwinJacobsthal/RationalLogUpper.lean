import TwinJacobsthal.ContourLogMoments
import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
import TwinJacobsthal.TwinProductRounding
import TwinJacobsthal.QCoefficientRounding
import Mathlib.Data.Complex.ExponentialBounds

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

/-- A kernel-reducible choice of dyadic scaling, efficient at the certificate cutoff. -/
def logDyadicExponent (n : ℕ) : ℕ :=
  if n≤2 then 1 else if n≤4 then 2 else if n≤8 then 3 else if n≤16 then 4
  else if n≤32 then 5 else if n≤64 then 6 else if n≤128 then 7
  else if n≤256 then 8 else n

theorem le_pow_logDyadicExponent (n : ℕ) : n≤2^logDyadicExponent n := by
  unfold logDyadicExponent
  split_ifs <;> first | (norm_num; assumption) | exact Nat.lt_two_pow_self.le

end
end TwinJacobsthal

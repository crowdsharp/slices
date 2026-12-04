import TwinJacobsthal.T6ConstantFiniteChecker

open scoped BigOperators
namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem t6Constant_H_lower_certificate :
    (268664954/100000000:ℚ)≤wheelHarmonicRational 512 := by decide +kernel

theorem t6Constant_H_upper_certificate :
    wheelHarmonicRational 512≤(268664955/100000000:ℚ) := by decide +kernel

theorem t6Constant_J_lower_certificate :
    (628059089/100000000:ℚ)≤(∑ n∈Finset.range 512,wheelLogRationalLower n) := by decide +kernel

theorem t6Constant_J_upper_certificate :
    (∑ n∈Finset.range 512,wheelLogRationalUpper n)≤(628059293/100000000:ℚ) := by decide +kernel

theorem t6Constant_wheelCount_certificate :
    ((Finset.range 512).filter (fun n => 0<n ∧ n.Coprime 6)).card=171 := by decide +kernel

end TwinJacobsthal

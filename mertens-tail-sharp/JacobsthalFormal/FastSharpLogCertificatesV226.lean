import JacobsthalFormal.FastSharpLogEvaluatorV226
import JacobsthalFormal.FastSharpLogBlock0V226
import JacobsthalFormal.FastSharpLogBlock1V226
import JacobsthalFormal.FastSharpLogBlock2V226
import JacobsthalFormal.FastSharpLogBlock3V226

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000
namespace JacobsthalFormal
open JacobsthalLean

set_option maxHeartbeats 16000000 in
theorem sharpLogFiveFourths_checked :
    (NIV.frac 5 4 >>= logSmallRatio) = some sharpLogFiveFourths := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem sharpLogThirtyTwoTwentyFifths_checked :
    (NIV.frac 32 25 >>= logSmallRatio) = some sharpLogThirtyTwoTwentyFifths := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem sharpLogTenNinths_checked :
    (NIV.frac 10 9 >>= logSmallRatio) = some sharpLogTenNinths := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem sharpLogSixFifths_checked :
    (NIV.frac 6 5 >>= logSmallRatio) = some sharpLogSixFifths := by decide +kernel

theorem sharpLog2047_checked : sharpLogPosNat 2047 = some sharpLog2047 := by decide +kernel

end JacobsthalFormal

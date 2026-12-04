import JacobsthalFormal.Mod6WheelEvaluatorV227
import JacobsthalFormal.FastSharpLogBlock4V227
import JacobsthalFormal.FastSharpLogBlock5V227
import JacobsthalFormal.FastSharpLogBlock6V227
import JacobsthalFormal.FastSharpLogBlock7V227
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000
namespace JacobsthalFormal
open JacobsthalLean

theorem sharpLog4093_checked : sharpLogPosNat 4093 = some sharpLog4093 := by decide +kernel

theorem gammaMid1025_checked : gammaMid1025Eval = some gammaMid1025Iv := by decide +kernel
theorem stieltjesBlk0_512_checked : stieltjesBlockEval 0 512 = some stieltjesBlk0_512Iv := by decide +kernel
theorem stieltjesBlk1_513_checked : stieltjesBlockEval 512 513 = some stieltjesBlk1_513Iv := by decide +kernel
theorem stieltjesSub1025_checked : stieltjesSub1025Eval = some stieltjesSub1025Iv := by decide +kernel

end JacobsthalFormal

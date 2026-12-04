import JacobsthalFormal.MertensWeightedConstantBoundsV225
import JacobsthalFormal.FastSharpLogEvaluatorV226

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000
namespace JacobsthalFormal
open JacobsthalLean

theorem gammaH8192_step0_checked : harmonicAccEval 0 1024 ⟨0, 0⟩ = some ⟨7509175672278133358, 7509175672278134352⟩ := by decide +kernel

theorem gammaH8192_step1_checked : harmonicAccEval 1024 1024 ⟨7509175672278133358, 7509175672278134352⟩ = some ⟨8202078771817715825, 8202078771817717838⟩ := by decide +kernel

theorem gammaH8192_step2_checked : harmonicAccEval 2048 1024 ⟨8202078771817715825, 8202078771817717838⟩ = some ⟨8607462510755443169, 8607462510755446204⟩ := by decide +kernel

theorem gammaH8192_step3_checked : harmonicAccEval 3072 1024 ⟨8607462510755443169, 8607462510755446204⟩ = some ⟨8895103896966320877, 8895103896966324932⟩ := by decide +kernel

theorem gammaH8192_step4_checked : harmonicAccEval 4096 1024 ⟨8895103896966320877, 8895103896966324932⟩ = some ⟨9118223036006169456, 9118223036006174533⟩ := by decide +kernel

theorem gammaH8192_step5_checked : harmonicAccEval 5120 1024 ⟨9118223036006169456, 9118223036006174533⟩ = some ⟨9300528317729791852, 9300528317729797953⟩ := by decide +kernel

theorem gammaH8192_step6_checked : harmonicAccEval 6144 1024 ⟨9300528317729791852, 9300528317729797953⟩ = some ⟨9454667372398686358, 9454667372398693481⟩ := by decide +kernel

theorem gammaH8192_step7_checked : harmonicAccEval 7168 1024 ⟨9454667372398686358, 9454667372398693481⟩ = some ⟨9588190046095304421, 9588190046095312566⟩ := by decide +kernel

def gammaH8192Iv : NIV := ⟨9588190046095304421, 9588190046095312566⟩
def gammaMid8192Iv : NIV := ⟨577215663659764884, 577215663659773848⟩

def gammaMid8192Eval : Option NIV := do
  let l ← sharpLogPosNat 8192
  let s ← NIV.subChecked gammaH8192Iv l
  let f ← NIV.frac 1 16384
  NIV.subChecked s f

theorem gammaMid8192_checked : gammaMid8192Eval = some gammaMid8192Iv := by decide +kernel

end JacobsthalFormal

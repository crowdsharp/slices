import JacobsthalFormal.MertensWeightedConstantBoundsV225
import JacobsthalFormal.FastSharpLogEvaluatorV226

/-! Integer certificates for the N = 256 Stieltjes and Euler approximants.
Their analytic interpretation is in ZetaStieltjesConstantsV226. -/
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000
namespace JacobsthalFormal
open JacobsthalLean

def stieltjesPosSumEval : ℕ → NIV → Option NIV
  | 0, acc => some acc
  | m + 1, acc => do
    let l ← sharpLogPosNat (m + 1)
    let term ← NIV.divChecked l (NIV.ofNat (m + 1))
    stieltjesPosSumEval m (NIV.add acc term)

def gammaMid257Eval : Option NIV := do
  let h ← harmonicAccEval 0 257 (NIV.ofNat 0)
  let l ← sharpLogPosNat 257
  let s ← NIV.subChecked h l
  let f ← NIV.frac 1 514
  NIV.subChecked s f

def stieltjesSub257Eval : Option NIV := do
  let l ← sharpLogPosNat 257
  let sq ← NIV.divChecked (NIV.mul l l) (NIV.ofNat 2)
  let tr ← NIV.divChecked l (NIV.ofNat 514)
  pure (NIV.add sq tr)

def gammaMid257Iv : NIV := ⟨577214403213888919, 577214403213889681⟩
def stieltjesPos257Iv : NIV := ⟨15334096980849121395, 15334096980849123076⟩
def stieltjesSub257Iv : NIV := ⟨15406918565847475208, 15406918565847478124⟩

set_option maxHeartbeats 16000000 in
theorem gammaMid257_checked : gammaMid257Eval = some gammaMid257Iv := by decide +kernel
set_option maxHeartbeats 16000000 in
theorem stieltjesPos257_checked :
    stieltjesPosSumEval 257 (NIV.ofNat 0) = some stieltjesPos257Iv := by decide +kernel
set_option maxHeartbeats 16000000 in
theorem stieltjesSub257_checked : stieltjesSub257Eval = some stieltjesSub257Iv := by decide +kernel

end JacobsthalFormal

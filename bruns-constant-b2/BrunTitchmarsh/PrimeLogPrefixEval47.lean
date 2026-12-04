import JacobsthalFormal.FastSharpLogEvaluatorV226

/-! Pure integer interval evaluation on externally supplied prime lists.
Primality and list completeness are established separately from evaluation. -/
namespace BrunTitchmarsh
open JacobsthalLean JacobsthalFormal
set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0

def primeLogListTerm47 (p : ℕ) : Option NIV := do
  let lp ← sharpLogPosNat p
  NIV.divChecked lp (NIV.ofNat (p*(p-1)))

def primeLogListEval47 : List ℕ → NIV → Option NIV
  | [], acc => some acc
  | p::ps, acc => do
      let v ← primeLogListTerm47 p
      primeLogListEval47 ps (NIV.add acc v)

end BrunTitchmarsh

import JacobsthalFormal.MertensWeightedConstantBoundsV225
import JacobsthalFormal.FastSharpLogEvaluatorV226
set_option autoImplicit false
set_option maxRecDepth 200000
namespace JacobsthalFormal
open JacobsthalLean

def mwBlock4 : NIV := ⟨97534634081032, 97534634081098⟩
def mwBlock5 : NIV := ⟨64689030279496, 64689030279560⟩
def mwBlock6 : NIV := ⟨45954900435391, 45954900435454⟩
def mwBlock7 : NIV := ⟨34807517755895, 34807517755957⟩
def mwPrefix4096 : NIV :=
  NIV.add (NIV.add (NIV.add (NIV.add mwPrefix2048 mwBlock4) mwBlock5) mwBlock6) mwBlock7
def sharpLog4093 : NIV := ⟨8317033476492402720, 8317033476492403476⟩

def gammaMid1025Iv : NIV := ⟨577215585583673170, 577215585583674817⟩
def stieltjesBlk0_512Iv : NIV := ⟨19391621666877102409, 19391621666877104723⟩
def stieltjesBlk1_513Iv : NIV := ⟨4568360583672536745, 4568360583672537691⟩
def stieltjesSub1025Iv : NIV := ⟨24032798566582386060, 24032798566582390576⟩

def gammaMid1025Eval : Option NIV := do
  let h ← harmonicAccEval 0 1025 (NIV.ofNat 0)
  let l ← sharpLogPosNat 1025
  let s ← NIV.subChecked h l
  let f ← NIV.frac 1 2050
  NIV.subChecked s f

def stieltjesBlockEval (start : ℕ) : ℕ → Option NIV
  | 0 => some (NIV.ofNat 0)
  | n + 1 => do
    let a ← stieltjesBlockEval start n
    let l ← sharpLogPosNat (start + n + 1)
    let term ← NIV.divChecked l (NIV.ofNat (start + n + 1))
    pure (NIV.add a term)

def stieltjesSub1025Eval : Option NIV := do
  let l ← sharpLogPosNat 1025
  let sq ← NIV.divChecked (NIV.mul l l) (NIV.ofNat 2)
  let tr ← NIV.divChecked l (NIV.ofNat 2050)
  pure (NIV.add sq tr)

end JacobsthalFormal

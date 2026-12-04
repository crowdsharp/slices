import JacobsthalFormal.FastSharpLogEvaluatorV226
import Mathlib.Data.Nat.Factorial.Basic

/-! Exact computational certificates for Table 3. Real-number soundness and
its application to the analytic constants are proved in ZetaConstantsCertifiedV226. -/
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000
namespace JacobsthalFormal
open JacobsthalLean

def piCertIv : NIV := ⟨3141592653589793238, 3141592653589793239⟩
def exp1CertIv : NIV := ⟨2718281828459029338, 2718281828459131679⟩
def log122CertIv : NIV := ⟨4804021044733256392, 4804021044733256833⟩
def kOrigIv : NIV := ⟨294856018684683845942, 294856018684683846732⟩
def kSharpIv : NIV := ⟨46856018684683845942, 46856018684683846732⟩
def bCertIv : NIV := ⟨6804021044733256392, 6804021044733256833⟩
def cOrigIv : NIV := ⟨2007206556296851148696, 2007206556296851284104⟩
def cSharpIv : NIV := ⟨319809337203003563480, 319809337203003589520⟩
def dOrigIv : NIV := ⟨299634553639043415102667019, 299634553639043489247708038⟩
def dSharpIv : NIV := ⟨47740835997797959803250532, 47740835997797972283397517⟩
def eOrigIv : NIV := ⟨1133847945011906600731455293, 1133847945011926400460557248⟩
def eSharpIv : NIV := ⟨180656241235646924774035575, 180656241235650081991717339⟩
def a0Orig133Iv : NIV := ⟨4027683838511363068, 4027683838511438566⟩
def a0Sharp120Iv : NIV := ⟨1106977220960015532, 1106977220960036478⟩

def evalKOrig : Option NIV := do
  let f ← NIV.frac 5 4
  let q ← NIV.divChecked f sharpLogSixFifths
  pure (NIV.add (NIV.ofNat 288) q)

def evalKSharp : Option NIV := do
  let f ← NIV.frac 5 4
  let q ← NIV.divChecked f sharpLogSixFifths
  pure (NIV.add (NIV.ofNat 40) q)

def evalDOrig : Option NIV := do
  let q ← NIV.divChecked (NIV.mul (NIV.add (NIV.mul (NIV.ofNat 4000) cOrigIv) (NIV.ofNat 4)) bCertIv) sharpLogSixFifths
  pure (NIV.add q (NIV.mul (NIV.ofNat 1216) bCertIv))

def evalDSharp : Option NIV := do
  let q ← NIV.divChecked (NIV.mul (NIV.add (NIV.mul (NIV.ofNat 4000) cSharpIv) (NIV.ofNat 4)) bCertIv) sharpLogSixFifths
  pure (NIV.add q (NIV.mul (NIV.ofNat 160) bCertIv))

def evalEOrig : Option NIV := do
  let t2 ← NIV.divChecked (NIV.mul (NIV.mul (NIV.ofNat 2) exp1CertIv) (NIV.add (NIV.ofNat 1) dOrigIv)) piCertIv
  let t3 ← NIV.divChecked (NIV.mul (NIV.ofNat 6) exp1CertIv) piCertIv
  pure (NIV.add (NIV.add (NIV.mul (NIV.ofNat 2) (NIV.add (NIV.mul (NIV.ofNat 4000) cOrigIv) dOrigIv)) t2) t3)

def evalESharp : Option NIV := do
  let t2 ← NIV.divChecked (NIV.mul (NIV.mul (NIV.ofNat 2) exp1CertIv) (NIV.add (NIV.ofNat 1) dSharpIv)) piCertIv
  let t3 ← NIV.divChecked (NIV.mul (NIV.ofNat 6) exp1CertIv) piCertIv
  pure (NIV.add (NIV.add (NIV.mul (NIV.ofNat 2) (NIV.add (NIV.mul (NIV.ofNat 4000) cSharpIv) dSharpIv)) t2) t3)

def evalA0Orig133 : Option NIV := do
  let sq4 := NIV.squareN (NIV.add (NIV.ofNat 1) (NIV.mul (NIV.ofNat 2) sharpLogTwo)) 1
  let eSc ← NIV.divChecked eOrigIv (NIV.ofNat 1000000000)
  let f16 ← NIV.frac 20922789888000 1000000000000
  let cSc ← NIV.divChecked (NIV.mul (NIV.ofNat 4000) cOrigIv) (NIV.ofNat 10000000)
  pure (NIV.mul (NIV.mul sq4 eSc) (NIV.mul f16 (NIV.squareN cSc 4)))

def evalA0Sharp120 : Option NIV := do
  let sq4 := NIV.squareN (NIV.add (NIV.ofNat 1) (NIV.mul (NIV.ofNat 2) sharpLogTwo)) 1
  let eSc ← NIV.divChecked eSharpIv (NIV.ofNat 100000000)
  let f16 ← NIV.frac 20922789888000 10000000000000000
  let cSc ← NIV.divChecked (NIV.mul (NIV.ofNat 4000) cSharpIv) (NIV.ofNat 1000000)
  pure (NIV.mul (NIV.mul sq4 eSc) (NIV.mul f16 (NIV.squareN cSc 4)))

set_option maxHeartbeats 16000000 in
theorem exp1CertIv_checked : NIV.expPos (NIV.ofNat 1) = some exp1CertIv := by decide +kernel
set_option maxHeartbeats 16000000 in
theorem log122CertIv_checked : sharpLogPosNat 122 = some log122CertIv := by decide +kernel
set_option maxHeartbeats 16000000 in
theorem evalKOrig_checked : evalKOrig = some kOrigIv := by decide +kernel
set_option maxHeartbeats 16000000 in
theorem evalKSharp_checked : evalKSharp = some kSharpIv := by decide +kernel
set_option maxHeartbeats 16000000 in
theorem bCertIv_checked : NIV.add log122CertIv (NIV.ofNat 2) = bCertIv := by decide +kernel
set_option maxHeartbeats 16000000 in
theorem cOrigIv_checked : NIV.add (NIV.ofNat 1) (NIV.mul kOrigIv bCertIv) = cOrigIv := by decide +kernel
set_option maxHeartbeats 16000000 in
theorem cSharpIv_checked : NIV.add (NIV.ofNat 1) (NIV.mul kSharpIv bCertIv) = cSharpIv := by decide +kernel
set_option maxHeartbeats 16000000 in
theorem evalDOrig_checked : evalDOrig = some dOrigIv := by decide +kernel
set_option maxHeartbeats 16000000 in
theorem evalDSharp_checked : evalDSharp = some dSharpIv := by decide +kernel
set_option maxHeartbeats 16000000 in
theorem evalEOrig_checked : evalEOrig = some eOrigIv := by decide +kernel
set_option maxHeartbeats 16000000 in
theorem evalESharp_checked : evalESharp = some eSharpIv := by decide +kernel
set_option maxHeartbeats 16000000 in
theorem evalA0Orig133_checked : evalA0Orig133 = some a0Orig133Iv := by decide +kernel
set_option maxHeartbeats 16000000 in
theorem evalA0Sharp120_checked : evalA0Sharp120 = some a0Sharp120Iv := by decide +kernel
set_option maxHeartbeats 16000000 in
theorem fact16_val_checked : Nat.factorial 16 = 20922789888000 := by decide +kernel

end JacobsthalFormal

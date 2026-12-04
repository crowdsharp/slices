import JacobsthalFormal.LogarithmCertificateData
import JacobsthalFormal.FastLogarithm

namespace JacobsthalFormal
open JacobsthalLean

def nivEqual (a b : NIV) : Bool := (a.lo==b.lo) && (a.hi==b.hi)

theorem nivEqual_sound {a b : NIV} (h : nivEqual a b=true) : a=b := by
  cases a
  cases b
  simp_all [nivEqual]

def optionNivEqual (a : Option NIV) (b : NIV) : Bool :=
  match a with | none => false | some v => nivEqual v b

theorem optionNivEqual_sound {a : Option NIV} {b : NIV} (h : optionNivEqual a b=true) : a=some b := by
  cases a with
  | none => simp [optionNivEqual] at h
  | some v => exact congrArg some (nivEqual_sound h)

def artanhTrace (w2 : NIV) : ℕ → NIV → NIV → List (NIV × NIV) → Bool
  | _,_,_,[] => true
  | k,pwr,ser,(p,s)::ts =>
    nivEqual p (NIV.mul pwr w2) &&
      optionNivEqual (do let t ← NIV.divChecked p (NIV.ofNat (2*k+1)); pure (NIV.add ser t)) s &&
      artanhTrace w2 (k+1) p s ts

theorem artanhTrace_sound (w2 : NIV) (k : ℕ) (pwr ser : NIV) (ts : List (NIV × NIV))
    (h : artanhTrace w2 k pwr ser ts=true) :
    NIV.artanhLoop w2 k ts.length pwr ser=some ((ts.map Prod.snd).getLastD ser) := by
  induction ts generalizing k pwr ser with
  | nil => exact LogarithmRecurrence419.zero_eq w2 pwr ser k
  | cons v ts ih =>
    rcases v with ⟨p,s⟩
    simp only [artanhTrace,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hp,hs⟩,ht⟩ := h
    have hp := nivEqual_sound hp
    have hs := optionNivEqual_sound hs
    simp only [Option.bind_eq_bind,Option.bind_eq_some'] at hs
    obtain ⟨t,hrt,hs⟩ := hs
    cases Option.some.inj hs
    simp only [List.length_cons,LogarithmRecurrence419.succ_eq,← hp,hrt,List.map_cons,List.getLastD_cons]
    exact ih (k+1) p (NIV.add ser t) ht

def certifiedLogOneTwo (c : LogSeriesCertificate) : Option NIV := do
  if c.arg.lo < ivScale ∨ 2*ivScale<c.arg.hi then none else do
  let num ← NIV.subChecked c.arg (NIV.ofNat 1)
  let w ← NIV.divChecked num (NIV.add c.arg (NIV.ofNat 1))
  if nivEqual w c.w=false ∨ c.trace.length≠9 then none else do
  if artanhTrace (NIV.mul c.w c.w) 1 c.w c.w c.trace then
    let ser := (c.trace.map Prod.snd).getLastD c.w
    some ⟨2*ser.lo,2*ser.hi+1000000000⟩
  else none

/- Abstract concrete interval operations for the certificate-equivalence proof,
   preserving both evaluator definitions through checked whole-function equality. -/
namespace CertificateRecurrence419
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let orig ← getConstInfo `JacobsthalFormal.certifiedLogOneTwo
  let some body := orig.value? | throwError "Expected evaluator definition"
  let opMulType := (← getConstInfo `JacobsthalLean.NIV.mul).type
  let opDivType := (← getConstInfo `JacobsthalLean.NIV.divChecked).type
  let opNatType := (← getConstInfo `JacobsthalLean.NIV.ofNat).type
  let opAddType := (← getConstInfo `JacobsthalLean.NIV.add).type
  let opSubType := (← getConstInfo `JacobsthalLean.NIV.subChecked).type
  let opTraceType := (← getConstInfo `JacobsthalFormal.artanhTrace).type
  withLocalDeclD `opMul opMulType fun opMul =>
   withLocalDeclD `opDiv opDivType fun opDiv =>
    withLocalDeclD `opNat opNatType fun opNat =>
     withLocalDeclD `opAdd opAddType fun opAdd =>
      withLocalDeclD `opSub opSubType fun opSub =>
       withLocalDeclD `opTrace opTraceType fun opTrace => do
        let value := body.replace fun e =>
          match e with
          | .const `JacobsthalLean.NIV.mul _ => some opMul
          | .const `JacobsthalLean.NIV.divChecked _ => some opDiv
          | .const `JacobsthalLean.NIV.ofNat _ => some opNat
          | .const `JacobsthalLean.NIV.add _ => some opAdd
          | .const `JacobsthalLean.NIV.subChecked _ => some opSub
          | .const `JacobsthalFormal.artanhTrace _ => some opTrace
          | _ => none
        let value ← mkLambdaFVars #[opMul, opDiv, opNat, opAdd, opSub, opTrace] value
        let type ← inferType value
        addDecl <| .defnDecl {
          name := `JacobsthalFormal.CertificateRecurrence419.abstractCertified
          levelParams := []
          type := type
          value := value
          hints := .abbrev
          safety := .safe }

theorem abstractCertified_fun_eq : JacobsthalFormal.certifiedLogOneTwo = abstractCertified JacobsthalLean.NIV.mul JacobsthalLean.NIV.divChecked JacobsthalLean.NIV.ofNat JacobsthalLean.NIV.add JacobsthalLean.NIV.subChecked JacobsthalFormal.artanhTrace := by
  delta JacobsthalFormal.certifiedLogOneTwo abstractCertified
  rfl

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let orig ← getConstInfo `JacobsthalFormal.logOneTwo
  let some body := orig.value? | throwError "Expected evaluator definition"
  let opMulType := (← getConstInfo `JacobsthalLean.NIV.mul).type
  let opDivType := (← getConstInfo `JacobsthalLean.NIV.divChecked).type
  let opNatType := (← getConstInfo `JacobsthalLean.NIV.ofNat).type
  let opAddType := (← getConstInfo `JacobsthalLean.NIV.add).type
  let opSubType := (← getConstInfo `JacobsthalLean.NIV.subChecked).type
  let opLoopType := (← getConstInfo `JacobsthalLean.NIV.artanhLoop).type
  withLocalDeclD `opMul opMulType fun opMul =>
   withLocalDeclD `opDiv opDivType fun opDiv =>
    withLocalDeclD `opNat opNatType fun opNat =>
     withLocalDeclD `opAdd opAddType fun opAdd =>
      withLocalDeclD `opSub opSubType fun opSub =>
       withLocalDeclD `opLoop opLoopType fun opLoop => do
        let value := body.replace fun e =>
          match e with
          | .const `JacobsthalLean.NIV.mul _ => some opMul
          | .const `JacobsthalLean.NIV.divChecked _ => some opDiv
          | .const `JacobsthalLean.NIV.ofNat _ => some opNat
          | .const `JacobsthalLean.NIV.add _ => some opAdd
          | .const `JacobsthalLean.NIV.subChecked _ => some opSub
          | .const `JacobsthalLean.NIV.artanhLoop _ => some opLoop
          | _ => none
        let value ← mkLambdaFVars #[opMul, opDiv, opNat, opAdd, opSub, opLoop] value
        let type ← inferType value
        addDecl <| .defnDecl {
          name := `JacobsthalFormal.CertificateRecurrence419.abstractLog
          levelParams := []
          type := type
          value := value
          hints := .abbrev
          safety := .safe }

theorem abstractLog_fun_eq : JacobsthalFormal.logOneTwo = abstractLog JacobsthalLean.NIV.mul JacobsthalLean.NIV.divChecked JacobsthalLean.NIV.ofNat JacobsthalLean.NIV.add JacobsthalLean.NIV.subChecked JacobsthalLean.NIV.artanhLoop := by
  delta JacobsthalFormal.logOneTwo abstractLog
  rfl

theorem abstract_eq (opMul : NIV → NIV → NIV)
    (opDiv : NIV → NIV → Option NIV)
    (opNat : Nat → NIV)
    (opAdd : NIV → NIV → NIV)
    (opSub : NIV → NIV → Option NIV)
    (opTrace : NIV → Nat → NIV → NIV → List (NIV × NIV) → Bool)
    (opLoop : NIV → Nat → Nat → NIV → NIV → Option NIV)
    (htrace : ∀ (w2 : NIV) (k : Nat) (pwr ser : NIV) (ts : List (NIV × NIV)),
      opTrace w2 k pwr ser ts = true →
      opLoop w2 k ts.length pwr ser = some ((ts.map Prod.snd).getLastD ser))
    {c : LogSeriesCertificate} {out : NIV}
    (he : abstractCertified opMul opDiv opNat opAdd opSub opTrace c = some out) :
    abstractLog opMul opDiv opNat opAdd opSub opLoop c.arg = some out := by
  unfold abstractCertified at he
  split at he
  next h => contradiction
  next hg =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some'] at he
    obtain ⟨num,hn,w,hw,he⟩ := he
    split at he
    next h => contradiction
    next h =>
      have hww : w=c.w := by
        apply nivEqual_sound
        cases hh : nivEqual w c.w <;> simp_all
      have hlen : c.trace.length=9 := by tauto
      split at he
      next ht =>
        have hs := htrace (opMul c.w c.w) 1 c.w c.w c.trace ht
        rw [hlen] at hs
        delta abstractLog
        simp only [if_neg hg,hn,hw,Option.bind_eq_bind,Option.some_bind,hww,hs]
        exact he
      next h => contradiction

end CertificateRecurrence419

theorem certifiedLogOneTwo_eq {c : LogSeriesCertificate} {out : NIV}
    (he : certifiedLogOneTwo c=some out) : logOneTwo c.arg=some out := by
  exact (congrFun CertificateRecurrence419.abstractLog_fun_eq c.arg).trans
    (CertificateRecurrence419.abstract_eq JacobsthalLean.NIV.mul JacobsthalLean.NIV.divChecked JacobsthalLean.NIV.ofNat JacobsthalLean.NIV.add JacobsthalLean.NIV.subChecked artanhTrace NIV.artanhLoop artanhTrace_sound
      ((congrFun CertificateRecurrence419.abstractCertified_fun_eq c).symm.trans he))

theorem certifiedLogOneTwo_sound {c : LogSeriesCertificate} {out : NIV} {y : ℝ}
    (hy : Encloses c.arg y) (he : certifiedLogOneTwo c=some out) : Encloses out (Real.log y) :=
  encloses_logOneTwo hy (certifiedLogOneTwo_eq he)

end JacobsthalFormal

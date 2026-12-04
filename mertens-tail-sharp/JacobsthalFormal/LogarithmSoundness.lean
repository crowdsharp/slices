import JacobsthalFormal.LogarithmRemainder
import Lean

set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators
noncomputable section

def sqrtRealN (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => sqrtRealN (Real.sqrt x) n

theorem sqrtRealN_ge_one {x : ℝ} (hx : 1 ≤ x) (n : ℕ) : 1 ≤ sqrtRealN x n := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih (Real.one_le_sqrt.mpr hx)

theorem sqrtRealN_log {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    Real.log x = ((2^n : ℕ) : ℝ)*Real.log (sqrtRealN x n) := by
  induction n generalizing x with
  | zero => simp [sqrtRealN]
  | succ n ih =>
    have h := ih (Real.one_le_sqrt.mpr hx)
    rw [Real.log_sqrt (show 0 ≤ x by linarith)] at h
    simp only [sqrtRealN, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    linarith

theorem encloses_sqrtIterN {a c : NIV} {x : ℝ} (ha : Encloses a x) (n : ℕ)
    (hc : NIV.sqrtIterN a n = some c) : Encloses c (sqrtRealN x n) := by
  induction n generalizing a c x with
  | zero =>
    simp only [NIV.sqrtIterN, Option.some.injEq] at hc
    subst c
    exact ha
  | succ n ih =>
    cases hs : NIV.sqrtChecked a with
    | none => simp [NIV.sqrtIterN, hs] at hc
    | some b =>
      simp only [NIV.sqrtIterN, hs] at hc
      exact ih (encloses_sqrt ha hs) hc

theorem oddLogSum_succ (w : ℝ) (k : ℕ) :
    oddLogSum w (k+1) = oddLogSum w k + w^(2*k+1)/(2*k+1) :=
  Finset.sum_range_succ _ _

/- Lean 4.19 eagerly reduces the concrete interval arithmetic while generating
   the recursive equation theorem. Abstract the four interval operations from
   the existing evaluator body, then prove the equations generically. The bridge
   is kernel-checked definitional equality of whole functions; no evaluator or
   theorem statement is changed. addDecl checks the generated safe definition. -/
namespace LogarithmRecurrence419
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let orig ← getConstInfo `JacobsthalLean.NIV.artanhLoop
  let some body := orig.value? | throwError "Expected evaluator definition"
  let mulType := (← getConstInfo `JacobsthalLean.NIV.mul).type
  let divType := (← getConstInfo `JacobsthalLean.NIV.divChecked).type
  let natType := (← getConstInfo `JacobsthalLean.NIV.ofNat).type
  let addType := (← getConstInfo `JacobsthalLean.NIV.add).type
  withLocalDeclD `mul mulType fun mul =>
   withLocalDeclD `divide divType fun divide =>
    withLocalDeclD `natIv natType fun natIv =>
     withLocalDeclD `add addType fun add => do
      let value := body.replace fun e =>
        match e with
        | .const `JacobsthalLean.NIV.mul _ => some mul
        | .const `JacobsthalLean.NIV.divChecked _ => some divide
        | .const `JacobsthalLean.NIV.ofNat _ => some natIv
        | .const `JacobsthalLean.NIV.add _ => some add
        | _ => none
      let value ← mkLambdaFVars #[mul, divide, natIv, add] value
      let type ← inferType value
      addDecl <| .defnDecl {
        name := `JacobsthalFormal.LogarithmRecurrence419.abstractLoop
        levelParams := []
        type := type
        value := value
        hints := .abbrev
        safety := .safe }

theorem original_fun_eq :
    NIV.artanhLoop = abstractLoop NIV.mul NIV.divChecked NIV.ofNat NIV.add := by
  delta NIV.artanhLoop abstractLoop
  rfl

theorem original_eq (w2 pwr ser : NIV) (k fuel : Nat) :
    NIV.artanhLoop w2 k fuel pwr ser =
      abstractLoop NIV.mul NIV.divChecked NIV.ofNat NIV.add w2 k fuel pwr ser :=
  congrFun (congrFun (congrFun (congrFun (congrFun original_fun_eq w2) k) fuel) pwr) ser

theorem abstract_zero_eq (mul : NIV → NIV → NIV) (divide : NIV → NIV → Option NIV)
    (natIv : Nat → NIV) (add : NIV → NIV → NIV)
    (w2 : NIV) (k : Nat) (pwr ser : NIV) :
    abstractLoop mul divide natIv add w2 k 0 pwr ser = some ser := by rfl

theorem abstract_succ_eq (mul : NIV → NIV → NIV) (divide : NIV → NIV → Option NIV)
    (natIv : Nat → NIV) (add : NIV → NIV → NIV)
    (w2 : NIV) (k fuel : Nat) (pwr ser : NIV) :
    abstractLoop mul divide natIv add w2 k (fuel+1) pwr ser =
      (match divide (mul pwr w2) (natIv (2*k+1)) with
       | none => none
       | some term => abstractLoop mul divide natIv add w2 (k+1) fuel (mul pwr w2) (add ser term)) := by rfl

theorem zero_eq (w2 pwr ser : NIV) (k : Nat) : NIV.artanhLoop w2 k 0 pwr ser = some ser := by
  rw [original_eq]
  exact abstract_zero_eq _ _ _ _ _ _ _ _

theorem succ_eq (w2 pwr ser : NIV) (k fuel : Nat) :
    NIV.artanhLoop w2 k (fuel+1) pwr ser =
      (match NIV.divChecked (NIV.mul pwr w2) (NIV.ofNat (2*k+1)) with
       | none => none
       | some term => NIV.artanhLoop w2 (k+1) fuel (NIV.mul pwr w2) (NIV.add ser term)) := by
  simpa only [← original_eq] using
    abstract_succ_eq NIV.mul NIV.divChecked NIV.ofNat NIV.add w2 k fuel pwr ser
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let orig ← getConstInfo `JacobsthalLean.NIV.lnGe1Scalar
  let some body := orig.value? | throwError "Expected scalar evaluator definition"
  let mulType := (← getConstInfo `JacobsthalLean.NIV.mul).type
  let divideType := (← getConstInfo `JacobsthalLean.NIV.divChecked).type
  let natIvType := (← getConstInfo `JacobsthalLean.NIV.ofNat).type
  let addType := (← getConstInfo `JacobsthalLean.NIV.add).type
  let subtractType := (← getConstInfo `JacobsthalLean.NIV.subChecked).type
  let sqrtIterType := (← getConstInfo `JacobsthalLean.NIV.sqrtIterN).type
  let artanhType := (← getConstInfo `JacobsthalLean.NIV.artanhLoop).type
  withLocalDeclD `mul mulType fun mul =>
   withLocalDeclD `divide divideType fun divide =>
    withLocalDeclD `natIv natIvType fun natIv =>
     withLocalDeclD `add addType fun add =>
      withLocalDeclD `subtract subtractType fun subtract =>
       withLocalDeclD `sqrtIter sqrtIterType fun sqrtIter =>
        withLocalDeclD `artanh artanhType fun artanh => do
         let value := body.replace fun e =>
           match e with
           | .const `JacobsthalLean.NIV.mul _ => some mul
           | .const `JacobsthalLean.NIV.divChecked _ => some divide
           | .const `JacobsthalLean.NIV.ofNat _ => some natIv
           | .const `JacobsthalLean.NIV.add _ => some add
           | .const `JacobsthalLean.NIV.subChecked _ => some subtract
           | .const `JacobsthalLean.NIV.sqrtIterN _ => some sqrtIter
           | .const `JacobsthalLean.NIV.artanhLoop _ => some artanh
           | _ => none
         let value ← mkLambdaFVars #[mul, divide, natIv, add, subtract, sqrtIter, artanh] value
         let type ← inferType value
         addDecl <| .defnDecl {
           name := `JacobsthalFormal.LogarithmRecurrence419.abstractScalar
           levelParams := []
           type := type
           value := value
           hints := .abbrev
           safety := .safe }

theorem scalar_fun_eq : NIV.lnGe1Scalar = abstractScalar NIV.mul NIV.divChecked NIV.ofNat NIV.add NIV.subChecked NIV.sqrtIterN NIV.artanhLoop := by
  delta NIV.lnGe1Scalar abstractScalar
  rfl

theorem abstractScalar_eq (mul : NIV → NIV → NIV)
    (divide : NIV → NIV → Option NIV)
    (natIv : Nat → NIV)
    (add : NIV → NIV → NIV)
    (subtract : NIV → NIV → Option NIV)
    (sqrtIter : NIV → Nat → Option NIV)
    (artanh : NIV → Nat → Nat → NIV → NIV → Option NIV) (yScaled : Nat) :
    abstractScalar mul divide natIv add subtract sqrtIter artanh yScaled =
  if yScaled < ivScale then none
  else if yScaled == ivScale then some ⟨0, 0⟩
  else
    match sqrtIter ⟨yScaled, yScaled⟩ 11 with
    | none => none
    | some cur =>
      match subtract cur (natIv 1) with
      | none => none
      | some num =>
        match divide num (add cur (natIv 1)) with
        | none => none
        | some w =>
          if !(w.hi < ivScale / 50) then none
          else
            let w2 := mul w w
            match artanh w2 1 9 w w with
            | none => none
            | some ser =>
              let twoSer : NIV := ⟨2 * ser.lo, 2 * ser.hi + 2⟩
              some (mul (natIv 2048) twoSer) := by rfl

theorem scalar_eq_def (yScaled : Nat) : NIV.lnGe1Scalar yScaled =
  if yScaled < ivScale then none
  else if yScaled == ivScale then some ⟨0, 0⟩
  else
    match NIV.sqrtIterN ⟨yScaled, yScaled⟩ 11 with
    | none => none
    | some cur =>
      match NIV.subChecked cur (NIV.ofNat 1) with
      | none => none
      | some num =>
        match NIV.divChecked num (NIV.add cur (NIV.ofNat 1)) with
        | none => none
        | some w =>
          if !(w.hi < ivScale / 50) then none
          else
            let w2 := NIV.mul w w
            match NIV.artanhLoop w2 1 9 w w with
            | none => none
            | some ser =>
              let twoSer : NIV := ⟨2 * ser.lo, 2 * ser.hi + 2⟩
              some (NIV.mul (NIV.ofNat 2048) twoSer) := by
  exact (congrFun scalar_fun_eq yScaled).trans (abstractScalar_eq NIV.mul NIV.divChecked NIV.ofNat NIV.add NIV.subChecked NIV.sqrtIterN NIV.artanhLoop yScaled)

end LogarithmRecurrence419

theorem encloses_artanhLoop {w2 pwr ser c : NIV} {w : ℝ} {k : ℕ}
    (hw2 : Encloses w2 (w*w)) (hp : Encloses pwr (w^(2*k+1)))
    (hs : Encloses ser (oddLogSum w (k+1))) (fuel : ℕ)
    (hc : NIV.artanhLoop w2 (k+1) fuel pwr ser = some c) :
    Encloses c (oddLogSum w (k+fuel+1)) := by
  induction fuel generalizing k pwr ser c with
  | zero =>
    have hsc : ser = c := Option.some.inj
      ((LogarithmRecurrence419.zero_eq w2 pwr ser (k+1)).symm.trans hc)
    subst c
    simpa only [Nat.add_zero] using hs
  | succ fuel ih =>
    have hstep := (LogarithmRecurrence419.succ_eq w2 pwr ser (k+1) fuel).symm.trans hc
    have hpnext : Encloses (NIV.mul pwr w2) (w^(2*(k+1)+1)) := by
      have he : w^(2*k+1)*(w*w) = w^(2*(k+1)+1) := by
        rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add]
        ring
      rw [← he]
      exact encloses_mul hp hw2
    cases ht : NIV.divChecked (NIV.mul pwr w2) (NIV.ofNat (2*(k+1)+1)) with
    | none => simp only [ht, reduceCtorEq] at hstep
    | some term =>
      have hterm := encloses_div hpnext (encloses_ofNat (2*(k+1)+1)) ht
      have hsum : Encloses (NIV.add ser term) (oddLogSum w (k+1+1)) := by
        rw [oddLogSum_succ]
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using encloses_add hs hterm
      have hcnext : NIV.artanhLoop w2 (k+1+1) fuel (NIV.mul pwr w2) (NIV.add ser term) = some c := by
        simpa only [ht] using hstep
      have h := ih hpnext hsum hcnext
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem encloses_lnGe1Scalar_abstract419
    (scalarMul : NIV → NIV → NIV)
    (scalarDiv : NIV → NIV → Option NIV)
    (scalarNat : Nat → NIV)
    (scalarAdd : NIV → NIV → NIV)
    (scalarSub : NIV → NIV → Option NIV)
    (scalarSqrt : NIV → Nat → Option NIV)
    (scalarArtanh : NIV → Nat → Nat → NIV → NIV → Option NIV)
    (h_mul : ∀ {a b : NIV} {x y : ℝ}, Encloses a x → Encloses b y → Encloses (scalarMul a b) (x*y))
    (h_div : ∀ {a b c : NIV} {x y : ℝ}, Encloses a x → Encloses b y → scalarDiv a b = some c → Encloses c (x/y))
    (h_nat : ∀ n : Nat, Encloses (scalarNat n) (n : ℝ))
    (h_add : ∀ {a b : NIV} {x y : ℝ}, Encloses a x → Encloses b y → Encloses (scalarAdd a b) (x+y))
    (h_sub : ∀ {a b c : NIV} {x y : ℝ}, Encloses a x → Encloses b y → scalarSub a b = some c → Encloses c (x-y))
    (h_sqrt : ∀ {a c : NIV} {x : ℝ}, Encloses a x → (n : Nat) → scalarSqrt a n = some c → Encloses c (sqrtRealN x n))
    (h_artanh : ∀ {w2 pwr ser c : NIV} {w : ℝ} {k : Nat},
      Encloses w2 (w*w) → Encloses pwr (w^(2*k+1)) → Encloses ser (oddLogSum w (k+1)) →
      (fuel : Nat) → scalarArtanh w2 (k+1) fuel pwr ser = some c → Encloses c (oddLogSum w (k+fuel+1)))
    {n : Nat} {c : NIV}
    (hc : LogarithmRecurrence419.abstractScalar scalarMul scalarDiv scalarNat scalarAdd scalarSub scalarSqrt scalarArtanh n = some c) :
    Encloses c (Real.log ((n : ℝ)/ivScale)) := by
  by_cases hn : n < ivScale
  · simp [LogarithmRecurrence419.abstractScalar_eq, hn] at hc
  have hnS : ivScale ≤ n := by omega
  have hy : (1 : ℝ) ≤ (n:ℝ)/ivScale := by
    apply (le_div_iff₀ scale_pos).mpr
    simpa using (show (ivScale:ℝ) ≤ n by exact_mod_cast hnS)
  by_cases he : n = ivScale
  · subst n
    have hc0 : (⟨0,0⟩ : NIV) = c := by simpa [LogarithmRecurrence419.abstractScalar_eq] using hc
    rw [← hc0]
    simp [Encloses, scale_pos.ne']
  have hbe : (n == ivScale) = false := by simp [he]
  simp only [LogarithmRecurrence419.abstractScalar_eq, if_neg hn, hbe, Bool.false_eq_true, if_false] at hc
  cases hroot : scalarSqrt ⟨n,n⟩ 11 with
  | none => simp [hroot] at hc
  | some cur =>
    rw [hroot] at hc
    dsimp only at hc
    have hpoint : Encloses (⟨n,n⟩ : NIV) ((n:ℝ)/ivScale) := by
      constructor <;> simp [div_mul_cancel₀ _ scale_pos.ne']
    have hcur := h_sqrt hpoint 11 hroot
    let y := sqrtRealN ((n:ℝ)/ivScale) 11
    have hy1 : 1 ≤ y := sqrtRealN_ge_one hy 11
    cases hsub : scalarSub cur (scalarNat 1) with
    | none => simp [hsub] at hc
    | some num =>
      rw [hsub] at hc
      dsimp only at hc
      have hnum : Encloses num (y-1) := h_sub hcur (by simpa using h_nat 1) hsub
      have hden : Encloses (scalarAdd cur (scalarNat 1)) (y+1) := h_add hcur (by simpa using h_nat 1)
      cases hdiv : scalarDiv num (scalarAdd cur (scalarNat 1)) with
      | none => simp [hdiv] at hc
      | some w =>
        rw [hdiv] at hc
        dsimp only at hc
        have hw : Encloses w ((y-1)/(y+1)) := h_div hnum hden hdiv
        split at hc
        next => contradiction
        next hg =>
          have hg' : w.hi < ivScale/50 := by simpa using hg
          have hsmall : (y-1)/(y+1) ≤ 1/50 := by
            have hh : (w.hi:ℝ) < (ivScale:ℝ)/50 := by
              have he : ((ivScale/50:ℕ):ℝ) = (ivScale:ℝ)/50 := by norm_num [ivScale]
              rw [← he]
              exact_mod_cast hg'
            have hp := scale_pos
            nlinarith [hw.2]
          cases hsum : scalarArtanh (scalarMul w w) 1 9 w w with
          | none => simp [hsum] at hc
          | some ser =>
            simp only [hsum, Option.some.injEq] at hc
            subst c
            have hp : Encloses w (((y-1)/(y+1))^(2*0+1)) := by simpa using hw
            have hs : Encloses w (oddLogSum ((y-1)/(y+1)) (0+1)) := by
              simpa [oddLogSum] using hw
            have hpoly := h_artanh (h_mul hw hw) hp hs 9 hsum
            have hlog := encloses_log_padding hw.nonneg hsmall hpoly
            rw [log_from_ratio hy1] at hlog
            have hout := h_mul (h_nat 2048) hlog
            have hscale := sqrtRealN_log hy 11
            norm_num at hscale
            rwa [hscale]

theorem encloses_lnGe1Scalar {n : ℕ} {c : NIV} (hc : NIV.lnGe1Scalar n = some c) :
    Encloses c (Real.log ((n:ℝ)/ivScale)) := by
  apply encloses_lnGe1Scalar_abstract419 NIV.mul NIV.divChecked NIV.ofNat NIV.add NIV.subChecked NIV.sqrtIterN NIV.artanhLoop
    (fun ha hb => encloses_mul ha hb) (fun ha hb h => encloses_div ha hb h)
    encloses_ofNat (fun ha hb => encloses_add ha hb) (fun ha hb h => encloses_sub ha hb h)
    (fun ha n h => encloses_sqrtIterN ha n h)
    (fun hw hp hs fuel h => encloses_artanhLoop hw hp hs fuel h)
  exact (congrFun LogarithmRecurrence419.scalar_fun_eq n).symm.trans hc

theorem encloses_lnGe1 {a c : NIV} {x : ℝ} (ha : Encloses a x)
    (hc : NIV.lnGe1 a = some c) : Encloses c (Real.log x) := by
  unfold NIV.lnGe1 at hc
  split at hc
  next => contradiction
  next hg =>
    have hn : ivScale ≤ a.lo := by omega
    cases hl : NIV.lnGe1Scalar a.lo with
    | none => simp [hl] at hc
    | some lo =>
      cases hh : NIV.lnGe1Scalar a.hi with
      | none => simp [hh] at hc
      | some hi =>
        rw [hl,hh] at hc
        obtain ⟨cl,ch⟩ := mkChecked_values hc
        have hlo := encloses_lnGe1Scalar hl
        have hhi := encloses_lnGe1Scalar hh
        have hxl : (a.lo:ℝ)/ivScale ≤ x := (div_le_iff₀ scale_pos).mpr ha.1
        have hxh : x ≤ (a.hi:ℝ)/ivScale := (le_div_iff₀ scale_pos).mpr ha.2
        have hl1 : (1:ℝ) ≤ (a.lo:ℝ)/ivScale := by
          apply (le_div_iff₀ scale_pos).mpr
          simpa using (show (ivScale:ℝ) ≤ a.lo by exact_mod_cast hn)
        constructor
        · change (c.lo:ℝ) ≤ Real.log x * ivScale
          rw [cl]
          exact hlo.1.trans (mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith) hxl) scale_pos.le)
        · change Real.log x * ivScale ≤ (c.hi:ℝ)
          rw [ch]
          exact (mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith) hxh) scale_pos.le).trans hhi.2

theorem encloses_powGe1 {a b c : NIV} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y)
    (hc : NIV.powGe1 a b = some c) : Encloses c (x^y) := by
  unfold NIV.powGe1 at hc
  cases hl : NIV.lnGe1 a with
  | none => simp [hl] at hc
  | some l =>
    rw [hl] at hc
    have h := encloses_expPos (encloses_mul hb (encloses_lnGe1 ha hl)) hc
    have hx : 0 < x := by
      unfold NIV.lnGe1 at hl
      split at hl
      next => contradiction
      next hg =>
        have hs : (ivScale:ℝ) ≤ a.lo := by exact_mod_cast (show ivScale ≤ a.lo by omega)
        have hp := scale_pos
        nlinarith [ha.1]
    simpa [Real.rpow_def_of_pos hx, mul_comm] using h

end
end JacobsthalFormal

import BrunTitchmarsh.WideLogEval47
import Mathlib.Data.Rat.Cast.Order

namespace BrunTitchmarsh
open JacobsthalFormal JacobsthalLean

structure TailCell47 where
  a : ℕ
  b : ℕ
  la : NIV
  lb : NIV
  ly : NIV
  cap : ℕ
  deriving DecidableEq

def TailCellValid47 (m : ℕ) (c : TailCell47) : Prop :=
  m+50 < c.a ∧ c.a ≤ c.b ∧
  wideLogPosNat47 c.a = some c.la ∧ wideLogPosNat47 c.b = some c.lb ∧
  wideLogPosNat47 (c.a-m) = some c.ly ∧
  (2*(c.b-m : ℚ)/(c.ly.lo/1000000000000000000+121/50))*
    (c.la.hi/(1000000000000000000*c.a*(c.a-1))-
      c.lb.lo/(1000000000000000000*c.b*(c.b-1))) ≤ c.cap/1000000000000000000

instance (m : ℕ) (c : TailCell47) : Decidable (TailCellValid47 m c) := by
  unfold TailCellValid47
  infer_instance

def tailCellsValid47 (m : ℕ) : ℕ → List TailCell47 → Prop
  | _, [] => True
  | a, c::cs => c.a=a ∧ TailCellValid47 m c ∧ tailCellsValid47 m c.b cs

instance (m a : ℕ) (cs : List TailCell47) : Decidable (tailCellsValid47 m a cs) := by
  induction cs generalizing a with
  | nil => exact isTrue trivial
  | cons c cs ih => unfold tailCellsValid47; infer_instance

def tailCellsEnd47 : ℕ → List TailCell47 → ℕ
  | a, [] => a
  | _, c::cs => tailCellsEnd47 c.b cs

def tailCellsCap47 (cs : List TailCell47) : ℕ := (cs.map TailCell47.cap).sum

end BrunTitchmarsh

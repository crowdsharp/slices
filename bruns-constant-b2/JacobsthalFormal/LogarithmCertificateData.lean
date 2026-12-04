import JacobsthalLean.NatInterval

namespace JacobsthalFormal
open JacobsthalLean
structure LogSeriesCertificate where
  arg : NIV
  w : NIV
  trace : List (NIV × NIV)
  value : NIV
  shift : Nat
  deriving Repr, DecidableEq

end JacobsthalFormal

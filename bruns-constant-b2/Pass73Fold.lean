

namespace TwinBrunSieve.Certificate73
def upperStep (u p : Nat) : Nat :=
  if p ≤ 2 then u else (u * (p*(p-2)) + ((p-1)^2-1)) / (p-1)^2
end TwinBrunSieve.Certificate73

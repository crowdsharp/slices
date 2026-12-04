import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace TwinBrunSieve.Certificate80

/-- Product of all primes below 550. The coverage lemma checks the needed divisibilities. -/
def smallProduct : ℕ := 2577426147548683169379880845613862450845254401055092509543183257270179188707233718999293223417932941038924189941484105421516996015467418326179536384362799440729804187886824533414953001905801090622787969540076319408964006230

def primeMask : ℕ := 467887068958184531071240652532699561550290443122266154980507956258578920991682538111229892929937435082762740896649826592980143067097705878341526409679299772972411052

def primeCheck (p : ℕ) : Bool :=
  if p ≤ 549 then primeMask.testBit p else decide (p ≤ 300000 ∧ p.Coprime smallProduct)

/-- All but the final factor are stored as ten-bit digits. A zero digit terminates a row. -/
def decode (q bits : ℕ) : ℕ → List ℕ × ℕ
  | 0 => ([],bits)
  | fuel+1 =>
    let d := bits % 1024
    let tail := bits / 1024
    if d=0 then (if q=1 then [] else [q],tail) else
      let result := decode (q/d) tail fuel
      (d::result.1,result.2)

def valid (q : ℕ) (fs : List ℕ) : Bool := decide (fs.prod=q) && fs.all primeCheck

end TwinBrunSieve.Certificate80

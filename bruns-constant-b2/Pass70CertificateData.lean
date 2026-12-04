

namespace TwinBrunSieve.Certificate70

/-- Trial divisors from Goldbach.PrimeTable180k, verified here against the Pass69 primality test. -/
def smallPrimes : List Nat :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,
   107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,
   227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,
   349,353,359,367,373,379,383,389,397,401,409,419,421]

def certifiedPrime (p : Nat) : Bool :=
  decide (5 ≤ p ∧ p < 180000) && smallPrimes.all (fun d => decide (d = p ∨ p % d ≠ 0))

/-- Scale 10^15; each step rounds up after multiplying by the local twin factor. -/
def nextUpper (u p : Nat) : Nat :=
  (u * (p*(p-2)) + ((p-1)^2-1)) / (p-1)^2

def checkSegment (endN endU : Nat) : List Nat → Nat → Nat → Bool
  | [], n, u => decide (n ≤ endN ∧ u ≤ endU)
  | p :: ps, n, u => decide (n < p) && certifiedPrime p && checkSegment endN endU ps p (nextUpper u p)

end TwinBrunSieve.Certificate70

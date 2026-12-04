import Pass77Shift

namespace TwinBrunSieve.Certificate77
open MeasureTheory Set

def chordBudget {K : Type*} [Field K] (C a b m : K) :=
  8*C*(1/a-1/b)*(a/(a+m)+b/(b+m))

end TwinBrunSieve.Certificate77

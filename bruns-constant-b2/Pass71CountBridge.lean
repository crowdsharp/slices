import Pass71DirectEquiv
import Pass71Counts

namespace TwinBrunSieve.Certificate71
theorem countHead_eq_pi (n : Nat) : countHead n = Direct.pi n := by
  classical
  induction n with
  | zero => rfl
  | succ n ih => simp only [countHead,Direct.pi,Direct.isPrime_iff_natPrime,ih]
end TwinBrunSieve.Certificate71

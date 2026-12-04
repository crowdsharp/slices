import Pass71CountBridge
import Pass72Interval
import Pass72Mesh

namespace TwinBrunSieve.Certificate72
open Certificate70 Certificate71
theorem Mesh.product_bound {a b s q l : Nat} (h : Mesh a b s q l) :
    twinPrefix a-twinPrefix b ≤ (3/4:ℝ)*((l:ℝ)/10^15) := by
  induction h with
  | start => simp
  | step _ hb ho hbc count _ _ loss ih =>
    have hc := Direct.of_walk (by omega) ho count
    simp only [← countHead_eq_pi] at hc
    have h := product_loss hb hbc hc loss
    push_cast
    linarith only [h,ih]

end TwinBrunSieve.Certificate72



import Pass71CountBridge
import Pass72Moments

namespace TwinBrunSieve.Certificate72
open Certificate70 Certificate71

theorem Mesh.moment_bounds {a b s q l : Nat} {z : Nat → ℝ} (h : Mesh a b s q l) (hz : UpperLogs z) :
    slopeSum z b-slopeSum z a ≤ (s:ℝ)/10^15 ∧ curveSum z b-curveSum z a ≤ (q:ℝ)/10^15 := by
  induction h with
  | start => simp
  | step _ hb ho hbc count hs hq _ ih =>
    have hc := Direct.of_walk (by omega) ho count
    simp only [← countHead_eq_pi] at hc
    have h := interval_moments hz hb hbc hc hs hq
    push_cast
    constructor
    · linarith only [ih.1,h.1]
    · linarith only [ih.2,h.2]
end TwinBrunSieve.Certificate72



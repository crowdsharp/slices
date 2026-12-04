import Pass90AngularWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace TwinBrunSieve.Certificate90Fourier
open Filter Topology

noncomputable def regularQ (y : ℝ) := (7/4)*Real.sqrt (y/6)

theorem cutoff_le_two_sqrt {y : ℝ} (hy : 1≤y) : ((⌊regularQ y⌋₊+1:ℕ):ℝ) ≤ 3*Real.sqrt y := by
  have h0 : 0≤y := (by linarith)
  have hq : 0≤regularQ y := by unfold regularQ; positivity
  have h := Nat.floor_le hq
  have h1 : 1≤Real.sqrt y := by simpa using Real.sqrt_le_sqrt hy
  have h2 := Real.sqrt_le_sqrt (show y/6≤y by linarith)
  push_cast
  unfold regularQ at h ⊢
  linarith only [h,h1,h2]

end TwinBrunSieve.Certificate90Fourier

import Pass90EveryOrigin
import Pass83Cover

namespace TwinBrunSieve.Certificate90Fourier
open Filter Topology Certificate76

noncomputable def intervalMass (x y : ℝ) : ℝ :=
  (twinPrimeCount (x+y)-twinPrimeCount x : ℕ)

theorem intervalMass_add {x a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    intervalMass x (a+b) = intervalMass x a+intervalMass (x+a) b := by
  have h1 := Certificate83.count_mono (show x≤x+a by linarith)
  have h2 := Certificate83.count_mono (show x+a≤x+a+b by linarith)
  unfold intervalMass
  rw [← add_assoc,Nat.cast_sub (h1.trans h2),Nat.cast_sub h1,Nat.cast_sub h2]
  ring

end TwinBrunSieve.Certificate90Fourier

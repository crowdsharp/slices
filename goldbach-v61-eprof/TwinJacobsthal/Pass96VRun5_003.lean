import TwinJacobsthal.Pass96VRun5_002
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket23277 : Bracket 23277 (24664089193,24664091271) := by
  have hr : runFast 23021 256 (24721754688,24721756745) = (24664089193,24664091271) := by decide +kernel
  have h := run_sound 256 vBracket23021
  change Bracket 23277 (run 23021 256 (24721754688,24721756745)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket23533 : Bracket 23533 (24619826231,24619828325) := by
  have hr : runFast 23277 256 (24664089193,24664091271) = (24619826231,24619828325) := by decide +kernel
  have h := run_sound 256 vBracket23277
  change Bracket 23533 (run 23277 256 (24664089193,24664091271)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket23789 : Bracket 23789 (24557435518,24557437637) := by
  have hr : runFast 23533 256 (24619826231,24619828325) = (24557435518,24557437637) := by decide +kernel
  have h := run_sound 256 vBracket23533
  change Bracket 23789 (run 23533 256 (24619826231,24619828325)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket24045 : Bracket 24045 (24497946685,24497948824) := by
  have hr : runFast 23789 256 (24557435518,24557437637) = (24497946685,24497948824) := by decide +kernel
  have h := run_sound 256 vBracket23789
  change Bracket 24045 (run 23789 256 (24557435518,24557437637)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket24195 : Bracket 24195 (24461397477,24461399630) := by
  have hr : runFast 24045 150 (24497946685,24497948824) = (24461397477,24461399630) := by decide +kernel
  have h := run_sound 150 vBracket24045
  change Bracket 24195 (run 24045 150 (24497946685,24497948824)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket24196 : Bracket 24196 (24461397477,24461399630) := by
  have hr : runFast 24195 1 (24461397477,24461399630) = (24461397477,24461399630) := by decide +kernel
  have h := run_sound 1 vBracket24195
  change Bracket 24196 (run 24195 1 (24461397477,24461399630)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket24452 : Bracket 24452 (24417198173,24417200344) := by
  have hr : runFast 24196 256 (24461397477,24461399630) = (24417198173,24417200344) := by decide +kernel
  have h := run_sound 256 vBracket24196
  change Bracket 24452 (run 24196 256 (24461397477,24461399630)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket24708 : Bracket 24708 (24375512535,24375514723) := by
  have hr : runFast 24452 256 (24417198173,24417200344) = (24375512535,24375514723) := by decide +kernel
  have h := run_sound 256 vBracket24452
  change Bracket 24708 (run 24452 256 (24417198173,24417200344)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket24964 : Bracket 24964 (24332369064,24332371270) := by
  have hr : runFast 24708 256 (24375512535,24375514723) = (24332369064,24332371270) := by decide +kernel
  have h := run_sound 256 vBracket24708
  change Bracket 24964 (run 24708 256 (24375512535,24375514723)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket25220 : Bracket 25220 (24283919462,24283921687) := by
  have hr : runFast 24964 256 (24332369064,24332371270) = (24283919462,24283921687) := by decide +kernel
  have h := run_sound 256 vBracket24964
  change Bracket 25220 (run 24964 256 (24332369064,24332371270)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket25476 : Bracket 25476 (24230344053,24230346303) := by
  have hr : runFast 25220 256 (24283919462,24283921687) = (24230344053,24230346303) := by decide +kernel
  have h := run_sound 256 vBracket25220
  change Bracket 25476 (run 25220 256 (24283919462,24283921687)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket25526 : Bracket 25526 (24228445346,24228447597) := by
  have hr : runFast 25476 50 (24230344053,24230346303) = (24228445346,24228447597) := by decide +kernel
  have h := run_sound 50 vBracket25476
  change Bracket 25526 (run 25476 50 (24230344053,24230346303)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96

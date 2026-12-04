import TwinJacobsthal.Pass96VRun7_000
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket183329 : Bracket 183329 (16998408417,16998422197) := by
  have hr : runFast 183073 256 (17001562961,17001576727) = (16998408417,16998422197) := by decide +kernel
  have h := run_sound 256 vBracket183073
  change Bracket 183329 (run 183073 256 (17001562961,17001576727)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket183585 : Bracket 183585 (16993405739,16993419543) := by
  have hr : runFast 183329 256 (16998408417,16998422197) = (16993405739,16993419543) := by decide +kernel
  have h := run_sound 256 vBracket183329
  change Bracket 183585 (run 183329 256 (16998408417,16998422197)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket183841 : Bracket 183841 (16990260962,16990274782) := by
  have hr : runFast 183585 256 (16993405739,16993419543) = (16990260962,16990274782) := by decide +kernel
  have h := run_sound 256 vBracket183585
  change Bracket 183841 (run 183585 256 (16993405739,16993419543)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket184097 : Bracket 184097 (16986198104,16986211944) := by
  have hr : runFast 183841 256 (16990260962,16990274782) = (16986198104,16986211944) := by decide +kernel
  have h := run_sound 256 vBracket183841
  change Bracket 184097 (run 183841 256 (16990260962,16990274782)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket184353 : Bracket 184353 (16982141774,16982155636) := by
  have hr : runFast 184097 256 (16986198104,16986211944) = (16982141774,16982155636) := by decide +kernel
  have h := run_sound 256 vBracket184097
  change Bracket 184353 (run 184097 256 (16986198104,16986211944)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket184609 : Bracket 184609 (16978828462,16978842342) := by
  have hr : runFast 184353 256 (16982141774,16982155636) = (16978828462,16978842342) := by decide +kernel
  have h := run_sound 256 vBracket184353
  change Bracket 184609 (run 184353 256 (16982141774,16982155636)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket184865 : Bracket 184865 (16974784737,16974798632) := by
  have hr : runFast 184609 256 (16978828462,16978842342) = (16974784737,16974798632) := by decide +kernel
  have h := run_sound 256 vBracket184609
  change Bracket 184865 (run 184609 256 (16978828462,16978842342)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket185121 : Bracket 185121 (16970931457,16970945370) := by
  have hr : runFast 184865 256 (16974784737,16974798632) = (16970931457,16970945370) := by decide +kernel
  have h := run_sound 256 vBracket184865
  change Bracket 185121 (run 184865 256 (16974784737,16974798632)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket185377 : Bracket 185377 (16966534516,16966548447) := by
  have hr : runFast 185121 256 (16970931457,16970945370) = (16966534516,16966548447) := by decide +kernel
  have h := run_sound 256 vBracket185121
  change Bracket 185377 (run 185121 256 (16970931457,16970945370)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket185633 : Bracket 185633 (16962876760,16962890709) := by
  have hr : runFast 185377 256 (16966534516,16966548447) = (16962876760,16962890709) := by decide +kernel
  have h := run_sound 256 vBracket185377
  change Bracket 185633 (run 185377 256 (16966534516,16966548447)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket185889 : Bracket 185889 (16958311447,16958325415) := by
  have hr : runFast 185633 256 (16962876760,16962890709) = (16958311447,16958325415) := by decide +kernel
  have h := run_sound 256 vBracket185633
  change Bracket 185889 (run 185633 256 (16962876760,16962890709)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket186145 : Bracket 186145 (16953753432,16953767421) := by
  have hr : runFast 185889 256 (16958311447,16958325415) = (16953753432,16953767421) := by decide +kernel
  have h := run_sound 256 vBracket185889
  change Bracket 186145 (run 185889 256 (16958311447,16958325415)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96

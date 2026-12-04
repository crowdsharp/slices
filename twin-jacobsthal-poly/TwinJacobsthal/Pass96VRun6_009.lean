import TwinJacobsthal.Pass96VRun6_008
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket91011 : Bracket 91011 (19143300461,19143307661) := by
  have hr : runFast 90755 256 (19152148379,19152155563) = (19143300461,19143307661) := by decide +kernel
  have h := run_sound 256 vBracket90755
  change Bracket 91011 (run 90755 256 (19152148379,19152155563)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket91267 : Bracket 91267 (19133641989,19133649209) := by
  have hr : runFast 91011 256 (19143300461,19143307661) = (19133641989,19133649209) := by decide +kernel
  have h := run_sound 256 vBracket91011
  change Bracket 91267 (run 91011 256 (19143300461,19143307661)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket91523 : Bracket 91523 (19124014142,19124021380) := by
  have hr : runFast 91267 256 (19133641989,19133649209) = (19124014142,19124021380) := by decide +kernel
  have h := run_sound 256 vBracket91267
  change Bracket 91523 (run 91267 256 (19133641989,19133649209)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket91779 : Bracket 91779 (19116503396,19116510649) := by
  have hr : runFast 91523 256 (19124014142,19124021380) = (19116503396,19116510649) := by decide +kernel
  have h := run_sound 256 vBracket91523
  change Bracket 91779 (run 91523 256 (19124014142,19124021380)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket92035 : Bracket 92035 (19106937527,19106944799) := by
  have hr : runFast 91779 256 (19116503396,19116510649) = (19106937527,19106944799) := by decide +kernel
  have h := run_sound 256 vBracket91779
  change Bracket 92035 (run 91779 256 (19116503396,19116510649)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket92291 : Bracket 92291 (19097818191,19097825482) := by
  have hr : runFast 92035 256 (19106937527,19106944799) = (19097818191,19097825482) := by decide +kernel
  have h := run_sound 256 vBracket92035
  change Bracket 92291 (run 92035 256 (19106937527,19106944799)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket92547 : Bracket 92547 (19087486554,19087493865) := by
  have hr : runFast 92291 256 (19097818191,19097825482) = (19087486554,19087493865) := by decide +kernel
  have h := run_sound 256 vBracket92291
  change Bracket 92547 (run 92291 256 (19097818191,19097825482)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket92803 : Bracket 92803 (19075544805,19075552137) := by
  have hr : runFast 92547 256 (19087486554,19087493865) = (19075544805,19075552137) := by decide +kernel
  have h := run_sound 256 vBracket92547
  change Bracket 92803 (run 92547 256 (19087486554,19087493865)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket93059 : Bracket 93059 (19066924319,19066931669) := by
  have hr : runFast 92803 256 (19075544805,19075552137) = (19066924319,19066931669) := by decide +kernel
  have h := run_sound 256 vBracket92803
  change Bracket 93059 (run 92803 256 (19075544805,19075552137)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket93315 : Bracket 93315 (19056287199,19056294570) := by
  have hr : runFast 93059 256 (19066924319,19066931669) = (19056287199,19056294570) := by decide +kernel
  have h := run_sound 256 vBracket93059
  change Bracket 93315 (run 93059 256 (19066924319,19066931669)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket93571 : Bracket 93571 (19046501753,19046509146) := by
  have hr : runFast 93315 256 (19056287199,19056294570) = (19046501753,19046509146) := by decide +kernel
  have h := run_sound 256 vBracket93315
  change Bracket 93571 (run 93315 256 (19056287199,19056294570)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket93827 : Bracket 93827 (19040404655,19040412060) := by
  have hr : runFast 93571 256 (19046501753,19046509146) = (19040404655,19040412060) := by decide +kernel
  have h := run_sound 256 vBracket93571
  change Bracket 93827 (run 93571 256 (19046501753,19046509146)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96

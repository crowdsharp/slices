import TwinJacobsthal.Pass96VRun6_009
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket93911 : Bracket 93911 (19037565226,19037572637) := by
  have hr : runFast 93827 84 (19040404655,19040412060) = (19037565226,19037572637) := by decide +kernel
  have h := run_sound 84 vBracket93827
  change Bracket 93911 (run 93827 84 (19040404655,19040412060)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket93912 : Bracket 93912 (19037159787,19037167199) := by
  have hr : runFast 93911 1 (19037565226,19037572637) = (19037159787,19037167199) := by decide +kernel
  have h := run_sound 1 vBracket93911
  change Bracket 93912 (run 93911 1 (19037565226,19037572637)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket94168 : Bracket 94168 (19027444134,19027451566) := by
  have hr : runFast 93912 256 (19037159787,19037167199) = (19027444134,19027451566) := by decide +kernel
  have h := run_sound 256 vBracket93912
  change Bracket 94168 (run 93912 256 (19037159787,19037167199)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket94424 : Bracket 94424 (19018971496,19018978947) := by
  have hr : runFast 94168 256 (19027444134,19027451566) = (19018971496,19018978947) := by decide +kernel
  have h := run_sound 256 vBracket94168
  change Bracket 94424 (run 94168 256 (19027444134,19027451566)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket94680 : Bracket 94680 (19009316906,19009324378) := by
  have hr : runFast 94424 256 (19018971496,19018978947) = (19009316906,19009324378) := by decide +kernel
  have h := run_sound 256 vBracket94424
  change Bracket 94680 (run 94424 256 (19018971496,19018978947)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket94936 : Bracket 94936 (19000095644,19000103138) := by
  have hr : runFast 94680 256 (19009316906,19009324378) = (19000095644,19000103138) := by decide +kernel
  have h := run_sound 256 vBracket94680
  change Bracket 94936 (run 94680 256 (19009316906,19009324378)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket95192 : Bracket 95192 (18990505056,18990512572) := by
  have hr : runFast 94936 256 (19000095644,19000103138) = (18990505056,18990512572) := by decide +kernel
  have h := run_sound 256 vBracket94936
  change Bracket 95192 (run 94936 256 (19000095644,19000103138)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket95448 : Bracket 95448 (18980545874,18980553412) := by
  have hr : runFast 95192 256 (18990505056,18990512572) = (18980545874,18980553412) := by decide +kernel
  have h := run_sound 256 vBracket95192
  change Bracket 95448 (run 95192 256 (18990505056,18990512572)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket95704 : Bracket 95704 (18972205453,18972213008) := by
  have hr : runFast 95448 256 (18980545874,18980553412) = (18972205453,18972213008) := by decide +kernel
  have h := run_sound 256 vBracket95448
  change Bracket 95704 (run 95448 256 (18980545874,18980553412)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket95960 : Bracket 95960 (18961517332,18961524908) := by
  have hr : runFast 95704 256 (18972205453,18972213008) = (18961517332,18961524908) := by decide +kernel
  have h := run_sound 256 vBracket95704
  change Bracket 95960 (run 95704 256 (18972205453,18972213008)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket96216 : Bracket 96216 (18954020067,18954027656) := by
  have hr : runFast 95960 256 (18961517332,18961524908) = (18954020067,18954027656) := by decide +kernel
  have h := run_sound 256 vBracket95960
  change Bracket 96216 (run 95960 256 (18961517332,18961524908)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket96472 : Bracket 96472 (18944972414,18944980020) := by
  have hr : runFast 96216 256 (18954020067,18954027656) = (18944972414,18944980020) := by decide +kernel
  have h := run_sound 256 vBracket96216
  change Bracket 96472 (run 96216 256 (18954020067,18954027656)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96

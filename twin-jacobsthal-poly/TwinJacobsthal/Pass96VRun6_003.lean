import TwinJacobsthal.Pass96VRun6_002
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket74099 : Bracket 74099 (19851892664,19851898632) := by
  have hr : runFast 73843 256 (19863706312,19863712263) = (19851892664,19851898632) := by decide +kernel
  have h := run_sound 256 vBracket73843
  change Bracket 74099 (run 73843 256 (19863706312,19863712263)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket74355 : Bracket 74355 (19838522944,19838528932) := by
  have hr : runFast 74099 256 (19851892664,19851898632) = (19838522944,19838528932) := by decide +kernel
  have h := run_sound 256 vBracket74099
  change Bracket 74355 (run 74099 256 (19851892664,19851898632)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket74611 : Bracket 74611 (19825209521,19825215533) := by
  have hr : runFast 74355 256 (19838522944,19838528932) = (19825209521,19825215533) := by decide +kernel
  have h := run_sound 256 vBracket74355
  change Bracket 74611 (run 74355 256 (19838522944,19838528932)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket74867 : Bracket 74867 (19813012911,19813018943) := by
  have hr : runFast 74611 256 (19825209521,19825215533) = (19813012911,19813018943) := by decide +kernel
  have h := run_sound 256 vBracket74611
  change Bracket 74867 (run 74611 256 (19825209521,19825215533)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket75123 : Bracket 75123 (19802444570,19802450617) := by
  have hr : runFast 74867 256 (19813012911,19813018943) = (19802444570,19802450617) := by decide +kernel
  have h := run_sound 256 vBracket74867
  change Bracket 75123 (run 74867 256 (19813012911,19813018943)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket75379 : Bracket 75379 (19789291371,19789297437) := by
  have hr : runFast 75123 256 (19802444570,19802450617) = (19789291371,19789297437) := by decide +kernel
  have h := run_sound 256 vBracket75123
  change Bracket 75379 (run 75123 256 (19802444570,19802450617)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket75635 : Bracket 75635 (19776716197,19776722283) := by
  have hr : runFast 75379 256 (19789291371,19789297437) = (19776716197,19776722283) := by decide +kernel
  have h := run_sound 256 vBracket75379
  change Bracket 75635 (run 75379 256 (19789291371,19789297437)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket75891 : Bracket 75891 (19764710214,19764716316) := by
  have hr : runFast 75635 256 (19776716197,19776722283) = (19764710214,19764716316) := by decide +kernel
  have h := run_sound 256 vBracket75635
  change Bracket 75891 (run 75635 256 (19776716197,19776722283)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket76147 : Bracket 76147 (19753793248,19753799366) := by
  have hr : runFast 75891 256 (19764710214,19764716316) = (19753793248,19753799366) := by decide +kernel
  have h := run_sound 256 vBracket75891
  change Bracket 76147 (run 75891 256 (19764710214,19764716316)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket76403 : Bracket 76403 (19742917644,19742923782) := by
  have hr : runFast 76147 256 (19753793248,19753799366) = (19742917644,19742923782) := by decide +kernel
  have h := run_sound 256 vBracket76147
  change Bracket 76403 (run 76147 256 (19753793248,19753799366)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket76410 : Bracket 76410 (19742400833,19742406972) := by
  have hr : runFast 76403 7 (19742917644,19742923782) = (19742400833,19742406972) := by decide +kernel
  have h := run_sound 7 vBracket76403
  change Bracket 76410 (run 76403 7 (19742917644,19742923782)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket76411 : Bracket 76411 (19742400833,19742406972) := by
  have hr : runFast 76410 1 (19742400833,19742406972) = (19742400833,19742406972) := by decide +kernel
  have h := run_sound 1 vBracket76410
  change Bracket 76411 (run 76410 1 (19742400833,19742406972)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96

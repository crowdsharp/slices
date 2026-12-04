import TwinJacobsthal.Pass96VRun6_029
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket151330 : Bracket 151330 (17546415043,17546426578) := by
  have hr : runFast 151329 1 (17546415043,17546426578) = (17546415043,17546426578) := by decide +kernel
  have h := run_sound 1 vBracket151329
  change Bracket 151330 (run 151329 1 (17546415043,17546426578)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket151586 : Bracket 151586 (17540391992,17540403548) := by
  have hr : runFast 151330 256 (17546415043,17546426578) = (17540391992,17540403548) := by decide +kernel
  have h := run_sound 256 vBracket151330
  change Bracket 151586 (run 151330 256 (17546415043,17546426578)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket151842 : Bracket 151842 (17534611832,17534623408) := by
  have hr : runFast 151586 256 (17540391992,17540403548) = (17534611832,17534623408) := by decide +kernel
  have h := run_sound 256 vBracket151586
  change Bracket 151842 (run 151586 256 (17540391992,17540403548)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket152098 : Bracket 152098 (17529305187,17529316781) := by
  have hr : runFast 151842 256 (17534611832,17534623408) = (17529305187,17529316781) := by decide +kernel
  have h := run_sound 256 vBracket151842
  change Bracket 152098 (run 151842 256 (17534611832,17534623408)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket152354 : Bracket 152354 (17525390256,17525401866) := by
  have hr : runFast 152098 256 (17529305187,17529316781) = (17525390256,17525401866) := by decide +kernel
  have h := run_sound 256 vBracket152098
  change Bracket 152354 (run 152098 256 (17529305187,17529316781)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket152610 : Bracket 152610 (17520103530,17520115159) := by
  have hr : runFast 152354 256 (17525390256,17525401866) = (17520103530,17520115159) := by decide +kernel
  have h := run_sound 256 vBracket152354
  change Bracket 152610 (run 152354 256 (17525390256,17525401866)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket152866 : Bracket 152866 (17514369453,17514381107) := by
  have hr : runFast 152610 256 (17520103530,17520115159) = (17514369453,17514381107) := by decide +kernel
  have h := run_sound 256 vBracket152610
  change Bracket 152866 (run 152610 256 (17520103530,17520115159)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket153122 : Bracket 153122 (17509562118,17509573788) := by
  have hr : runFast 152866 256 (17514369453,17514381107) = (17509562118,17509573788) := by decide +kernel
  have h := run_sound 256 vBracket152866
  change Bracket 153122 (run 152866 256 (17514369453,17514381107)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket153378 : Bracket 153378 (17505449982,17505461669) := by
  have hr : runFast 153122 256 (17509562118,17509573788) = (17505449982,17505461669) := by decide +kernel
  have h := run_sound 256 vBracket153122
  change Bracket 153378 (run 153122 256 (17509562118,17509573788)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket153634 : Bracket 153634 (17499976713,17499988419) := by
  have hr : runFast 153378 256 (17505449982,17505461669) = (17499976713,17499988419) := by decide +kernel
  have h := run_sound 256 vBracket153378
  change Bracket 153634 (run 153378 256 (17505449982,17505461669)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket153890 : Bracket 153890 (17496107659,17496119380) := by
  have hr : runFast 153634 256 (17499976713,17499988419) = (17496107659,17496119380) := by decide +kernel
  have h := run_sound 256 vBracket153634
  change Bracket 153890 (run 153634 256 (17499976713,17499988419)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket154146 : Bracket 154146 (17491110093,17491121834) := by
  have hr : runFast 153890 256 (17496107659,17496119380) = (17491110093,17491121834) := by decide +kernel
  have h := run_sound 256 vBracket153890
  change Bracket 154146 (run 153890 256 (17496107659,17496119380)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96

import TwinJacobsthal.Pass96VRange16384
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket16641 : Bracket 16641 (26393404888,26393406421) := by
  have hr : runFast 16385 256 (26470237580,26470239094) = (26393404888,26393406421) := by decide +kernel
  have h := run_sound 256 vBracket16385
  change Bracket 16641 (run 16385 256 (26470237580,26470239094)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket16897 : Bracket 16897 (26317921239,26317922789) := by
  have hr : runFast 16641 256 (26393404888,26393406421) = (26317921239,26317922789) := by decide +kernel
  have h := run_sound 256 vBracket16641
  change Bracket 16897 (run 16641 256 (26393404888,26393406421)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket17153 : Bracket 17153 (26234518561,26234520133) := by
  have hr : runFast 16897 256 (26317921239,26317922789) = (26234518561,26234520133) := by decide +kernel
  have h := run_sound 256 vBracket16897
  change Bracket 17153 (run 16897 256 (26317921239,26317922789)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket17237 : Bracket 17237 (26207065739,26207067318) := by
  have hr : runFast 17153 84 (26234518561,26234520133) = (26207065739,26207067318) := by decide +kernel
  have h := run_sound 84 vBracket17153
  change Bracket 17237 (run 17153 84 (26234518561,26234520133)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket17238 : Bracket 17238 (26207065739,26207067318) := by
  have hr : runFast 17237 1 (26207065739,26207067318) = (26207065739,26207067318) := by decide +kernel
  have h := run_sound 1 vBracket17237
  change Bracket 17238 (run 17237 1 (26207065739,26207067318)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket17494 : Bracket 17494 (26119760569,26119762173) := by
  have hr : runFast 17238 256 (26207065739,26207067318) = (26119760569,26119762173) := by decide +kernel
  have h := run_sound 256 vBracket17238
  change Bracket 17494 (run 17238 256 (26207065739,26207067318)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket17750 : Bracket 17750 (26045774466,26045776093) := by
  have hr : runFast 17494 256 (26119760569,26119762173) = (26045774466,26045776093) := by decide +kernel
  have h := run_sound 256 vBracket17494
  change Bracket 17750 (run 17494 256 (26119760569,26119762173)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket18006 : Bracket 18006 (25970178870,25970180513) := by
  have hr : runFast 17750 256 (26045774466,26045776093) = (25970178870,25970180513) := by decide +kernel
  have h := run_sound 256 vBracket17750
  change Bracket 18006 (run 17750 256 (26045774466,26045776093)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket18100 : Bracket 18100 (25941429438,25941431087) := by
  have hr : runFast 18006 94 (25970178870,25970180513) = (25941429438,25941431087) := by decide +kernel
  have h := run_sound 94 vBracket18006
  change Bracket 18100 (run 18006 94 (25970178870,25970180513)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket18101 : Bracket 18101 (25941429438,25941431087) := by
  have hr : runFast 18100 1 (25941429438,25941431087) = (25941429438,25941431087) := by decide +kernel
  have h := run_sound 1 vBracket18100
  change Bracket 18101 (run 18100 1 (25941429438,25941431087)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket18357 : Bracket 18357 (25859015214,25859016886) := by
  have hr : runFast 18101 256 (25941429438,25941431087) = (25859015214,25859016886) := by decide +kernel
  have h := run_sound 256 vBracket18101
  change Bracket 18357 (run 18101 256 (25941429438,25941431087)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket18613 : Bracket 18613 (25789120998,25789122689) := by
  have hr : runFast 18357 256 (25859015214,25859016886) = (25789120998,25789122689) := by decide +kernel
  have h := run_sound 256 vBracket18357
  change Bracket 18613 (run 18357 256 (25859015214,25859016886)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96

import TwinJacobsthal.Pass96VRun5_003
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket25527 : Bracket 25527 (24228445346,24228447597) := by
  have hr : runFast 25526 1 (24228445346,24228447597) = (24228445346,24228447597) := by decide +kernel
  have h := run_sound 1 vBracket25526
  change Bracket 25527 (run 25526 1 (24228445346,24228447597)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket25783 : Bracket 25783 (24177494436,24177496711) := by
  have hr : runFast 25527 256 (24228445346,24228447597) = (24177494436,24177496711) := by decide +kernel
  have h := run_sound 256 vBracket25527
  change Bracket 25783 (run 25527 256 (24228445346,24228447597)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket26039 : Bracket 26039 (24129029812,24129032109) := by
  have hr : runFast 25783 256 (24177494436,24177496711) = (24129029812,24129032109) := by decide +kernel
  have h := run_sound 256 vBracket25783
  change Bracket 26039 (run 25783 256 (24177494436,24177496711)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket26295 : Bracket 26295 (24082978975,24082981294) := by
  have hr : runFast 26039 256 (24129029812,24129032109) = (24082978975,24082981294) := by decide +kernel
  have h := run_sound 256 vBracket26039
  change Bracket 26295 (run 26039 256 (24129029812,24129032109)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket26551 : Bracket 26551 (24039248730,24039251070) := by
  have hr : runFast 26295 256 (24082978975,24082981294) = (24039248730,24039251070) := by decide +kernel
  have h := run_sound 256 vBracket26295
  change Bracket 26551 (run 26295 256 (24082978975,24082981294)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket26799 : Bracket 26799 (23992435177,23992437537) := by
  have hr : runFast 26551 248 (24039248730,24039251070) = (23992435177,23992437537) := by decide +kernel
  have h := run_sound 248 vBracket26551
  change Bracket 26799 (run 26551 248 (24039248730,24039251070)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket26800 : Bracket 26800 (23992435177,23992437537) := by
  have hr : runFast 26799 1 (23992435177,23992437537) = (23992435177,23992437537) := by decide +kernel
  have h := run_sound 1 vBracket26799
  change Bracket 26800 (run 26799 1 (23992435177,23992437537)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket27056 : Bracket 27056 (23946128130,23946130511) := by
  have hr : runFast 26800 256 (23992435177,23992437537) = (23946128130,23946130511) := by decide +kernel
  have h := run_sound 256 vBracket26800
  change Bracket 27056 (run 26800 256 (23992435177,23992437537)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket27312 : Bracket 27312 (23903866627,23903869028) := by
  have hr : runFast 27056 256 (23946128130,23946130511) = (23903866627,23903869028) := by decide +kernel
  have h := run_sound 256 vBracket27056
  change Bracket 27312 (run 27056 256 (23946128130,23946130511)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket27568 : Bracket 27568 (23867318875,23867321294) := by
  have hr : runFast 27312 256 (23903866627,23903869028) = (23867318875,23867321294) := by decide +kernel
  have h := run_sound 256 vBracket27312
  change Bracket 27568 (run 27312 256 (23903866627,23903869028)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket27824 : Bracket 27824 (23817434010,23817436453) := by
  have hr : runFast 27568 256 (23867318875,23867321294) = (23817434010,23817436453) := by decide +kernel
  have h := run_sound 256 vBracket27568
  change Bracket 27824 (run 27568 256 (23867318875,23867321294)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket28080 : Bracket 28080 (23778274184,23778276645) := by
  have hr : runFast 27824 256 (23817434010,23817436453) = (23778274184,23778276645) := by decide +kernel
  have h := run_sound 256 vBracket27824
  change Bracket 28080 (run 27824 256 (23817434010,23817436453)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96

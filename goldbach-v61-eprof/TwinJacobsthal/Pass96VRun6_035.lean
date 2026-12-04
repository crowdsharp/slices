import TwinJacobsthal.Pass96VRun6_034
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket166399 : Bracket 166399 (17273591670,17273604261) := by
  have hr : runFast 166143 256 (17278163645,17278176221) = (17273591670,17273604261) := by decide +kernel
  have h := run_sound 256 vBracket166143
  change Bracket 166399 (run 166143 256 (17278163645,17278176221)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket166655 : Bracket 166655 (17269235818,17269248429) := by
  have hr : runFast 166399 256 (17273591670,17273604261) = (17269235818,17269248429) := by decide +kernel
  have h := run_sound 256 vBracket166399
  change Bracket 166655 (run 166399 256 (17273591670,17273604261)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket166911 : Bracket 166911 (17264473444,17264486073) := by
  have hr : runFast 166655 256 (17269235818,17269248429) = (17264473444,17264486073) := by decide +kernel
  have h := run_sound 256 vBracket166655
  change Bracket 166911 (run 166655 256 (17269235818,17269248429)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket167167 : Bracket 167167 (17259099862,17259112512) := by
  have hr : runFast 166911 256 (17264473444,17264486073) = (17259099862,17259112512) := by decide +kernel
  have h := run_sound 256 vBracket166911
  change Bracket 167167 (run 166911 256 (17264473444,17264486073)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket167423 : Bracket 167423 (17254973519,17254986184) := by
  have hr : runFast 167167 256 (17259099862,17259112512) = (17254973519,17254986184) := by decide +kernel
  have h := run_sound 256 vBracket167167
  change Bracket 167423 (run 167167 256 (17259099862,17259112512)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket167679 : Bracket 167679 (17250442599,17250455283) := by
  have hr : runFast 167423 256 (17254973519,17254986184) = (17250442599,17250455283) := by decide +kernel
  have h := run_sound 256 vBracket167423
  change Bracket 167679 (run 167423 256 (17254973519,17254986184)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket167935 : Bracket 167935 (17246536897,17246549599) := by
  have hr : runFast 167679 256 (17250442599,17250455283) = (17246536897,17246549599) := by decide +kernel
  have h := run_sound 256 vBracket167679
  change Bracket 167935 (run 167679 256 (17250442599,17250455283)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket168191 : Bracket 168191 (17243253220,17243265935) := by
  have hr : runFast 167935 256 (17246536897,17246549599) = (17243253220,17243265935) := by decide +kernel
  have h := run_sound 256 vBracket167935
  change Bracket 168191 (run 167935 256 (17246536897,17246549599)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket168447 : Bracket 168447 (17239565062,17239577792) := by
  have hr : runFast 168191 256 (17243253220,17243265935) = (17239565062,17239577792) := by decide +kernel
  have h := run_sound 256 vBracket168191
  change Bracket 168447 (run 168191 256 (17243253220,17243265935)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket168644 : Bracket 168644 (17235883038,17235895780) := by
  have hr : runFast 168447 197 (17239565062,17239577792) = (17235883038,17235895780) := by decide +kernel
  have h := run_sound 197 vBracket168447
  change Bracket 168644 (run 168447 197 (17239565062,17239577792)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket168645 : Bracket 168645 (17235883038,17235895780) := by
  have hr : runFast 168644 1 (17235883038,17235895780) = (17235883038,17235895780) := by decide +kernel
  have h := run_sound 1 vBracket168644
  change Bracket 168645 (run 168644 1 (17235883038,17235895780)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket168901 : Bracket 168901 (17232207095,17232219852) := by
  have hr : runFast 168645 256 (17235883038,17235895780) = (17232207095,17232219852) := by decide +kernel
  have h := run_sound 256 vBracket168645
  change Bracket 168901 (run 168645 256 (17235883038,17235895780)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96

import TwinJacobsthal.Pass96VRange180000
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket180257 : Bracket 180257 (17044278898,17044292466) := by
  have hr : runFast 180001 256 (17047874921,17047888473) = (17044278898,17044292466) := by decide +kernel
  have h := run_sound 256 vBracket180001
  change Bracket 180257 (run 180001 256 (17047874921,17047888473)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket180513 : Bracket 180513 (17039743812,17039757401) := by
  have hr : runFast 180257 256 (17044278898,17044292466) = (17039743812,17039757401) := by decide +kernel
  have h := run_sound 256 vBracket180257
  change Bracket 180513 (run 180257 256 (17044278898,17044292466)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket180769 : Bracket 180769 (17036725340,17036738942) := by
  have hr : runFast 180513 256 (17039743812,17039757401) = (17036725340,17036738942) := by decide +kernel
  have h := run_sound 256 vBracket180513
  change Bracket 180769 (run 180513 256 (17039743812,17039757401)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket181025 : Bracket 181025 (17033899900,17033913514) := by
  have hr : runFast 180769 256 (17036725340,17036738942) = (17033899900,17033913514) := by decide +kernel
  have h := run_sound 256 vBracket180769
  change Bracket 181025 (run 180769 256 (17036725340,17036738942)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket181281 : Bracket 181281 (17030139259,17030152891) := by
  have hr : runFast 181025 256 (17033899900,17033913514) = (17030139259,17030152891) := by decide +kernel
  have h := run_sound 256 vBracket181025
  change Bracket 181281 (run 181025 256 (17033899900,17033913514)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket181537 : Bracket 181537 (17026947708,17026961354) := by
  have hr : runFast 181281 256 (17030139259,17030152891) = (17026947708,17026961354) := by decide +kernel
  have h := run_sound 256 vBracket181281
  change Bracket 181537 (run 181281 256 (17030139259,17030152891)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket181793 : Bracket 181793 (17022637232,17022650898) := by
  have hr : runFast 181537 256 (17026947708,17026961354) = (17022637232,17022650898) := by decide +kernel
  have h := run_sound 256 vBracket181537
  change Bracket 181793 (run 181537 256 (17026947708,17026961354)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket182049 : Bracket 182049 (17018521074,17018534760) := by
  have hr : runFast 181793 256 (17022637232,17022650898) = (17018521074,17018534760) := by decide +kernel
  have h := run_sound 256 vBracket181793
  change Bracket 182049 (run 181793 256 (17022637232,17022650898)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket182305 : Bracket 182305 (17014224089,17014237794) := by
  have hr : runFast 182049 256 (17018521074,17018534760) = (17014224089,17014237794) := by decide +kernel
  have h := run_sound 256 vBracket182049
  change Bracket 182305 (run 182049 256 (17018521074,17018534760)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket182561 : Bracket 182561 (17010307510,17010321235) := by
  have hr : runFast 182305 256 (17014224089,17014237794) = (17010307510,17010321235) := by decide +kernel
  have h := run_sound 256 vBracket182305
  change Bracket 182561 (run 182305 256 (17014224089,17014237794)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket182817 : Bracket 182817 (17005838413,17005852160) := by
  have hr : runFast 182561 256 (17010307510,17010321235) = (17005838413,17005852160) := by decide +kernel
  have h := run_sound 256 vBracket182561
  change Bracket 182817 (run 182561 256 (17010307510,17010321235)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket183073 : Bracket 183073 (17001562961,17001576727) := by
  have hr : runFast 182817 256 (17005838413,17005852160) = (17001562961,17001576727) := by decide +kernel
  have h := run_sound 256 vBracket182817
  change Bracket 183073 (run 182817 256 (17005838413,17005852160)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96

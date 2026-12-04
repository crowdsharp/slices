import TwinJacobsthal.Pass96VRun6_027
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket145489 : Bracket 145489 (17664584956,17664596068) := by
  have hr : runFast 145233 256 (17669932088,17669943178) = (17664584956,17664596068) := by decide +kernel
  have h := run_sound 256 vBracket145233
  change Bracket 145489 (run 145233 256 (17669932088,17669943178)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket145745 : Bracket 145745 (17659005374,17659016507) := by
  have hr : runFast 145489 256 (17664584956,17664596068) = (17659005374,17659016507) := by decide +kernel
  have h := run_sound 256 vBracket145489
  change Bracket 145745 (run 145489 256 (17664584956,17664596068)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket146001 : Bracket 146001 (17653679464,17653690617) := by
  have hr : runFast 145745 256 (17659005374,17659016507) = (17653679464,17653690617) := by decide +kernel
  have h := run_sound 256 vBracket145745
  change Bracket 146001 (run 145745 256 (17659005374,17659016507)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket146257 : Bracket 146257 (17648122641,17648133811) := by
  have hr : runFast 146001 256 (17653679464,17653690617) = (17648122641,17648133811) := by decide +kernel
  have h := run_sound 256 vBracket146001
  change Bracket 146257 (run 146001 256 (17653679464,17653690617)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket146513 : Bracket 146513 (17643541324,17643552507) := by
  have hr : runFast 146257 256 (17648122641,17648133811) = (17643541324,17643552507) := by decide +kernel
  have h := run_sound 256 vBracket146257
  change Bracket 146513 (run 146257 256 (17648122641,17648133811)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket146769 : Bracket 146769 (17638247600,17638258802) := by
  have hr : runFast 146513 256 (17643541324,17643552507) = (17638247600,17638258802) := by decide +kernel
  have h := run_sound 256 vBracket146513
  change Bracket 146769 (run 146513 256 (17643541324,17643552507)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket147025 : Bracket 147025 (17633205211,17633216431) := by
  have hr : runFast 146769 256 (17638247600,17638258802) = (17633205211,17633216431) := by decide +kernel
  have h := run_sound 256 vBracket146769
  change Bracket 147025 (run 146769 256 (17638247600,17638258802)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket147281 : Bracket 147281 (17628172935,17628184175) := by
  have hr : runFast 147025 256 (17633205211,17633216431) = (17628172935,17628184175) := by decide +kernel
  have h := run_sound 256 vBracket147025
  change Bracket 147281 (run 147025 256 (17633205211,17633216431)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket147537 : Bracket 147537 (17622671932,17622683195) := by
  have hr : runFast 147281 256 (17628172935,17628184175) = (17622671932,17622683195) := by decide +kernel
  have h := run_sound 256 vBracket147281
  change Bracket 147537 (run 147281 256 (17628172935,17628184175)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket147793 : Bracket 147793 (17616705812,17616717094) := by
  have hr : runFast 147537 256 (17622671932,17622683195) = (17616705812,17616717094) := by decide +kernel
  have h := run_sound 256 vBracket147537
  change Bracket 147793 (run 147537 256 (17622671932,17622683195)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket148049 : Bracket 148049 (17613132772,17613144068) := by
  have hr : runFast 147793 256 (17616705812,17616717094) = (17613132772,17613144068) := by decide +kernel
  have h := run_sound 256 vBracket147793
  change Bracket 148049 (run 147793 256 (17616705812,17616717094)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket148305 : Bracket 148305 (17607903289,17607914605) := by
  have hr : runFast 148049 256 (17613132772,17613144068) = (17607903289,17607914605) := by decide +kernel
  have h := run_sound 256 vBracket148049
  change Bracket 148305 (run 148049 256 (17613132772,17613144068)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96

import TwinJacobsthal.Pass96VRun6_016
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket113846 : Bracket 113846 (18415864886,18415873753) := by
  have hr : runFast 113590 256 (18422666845,18422675692) = (18415864886,18415873753) := by decide +kernel
  have h := run_sound 256 vBracket113590
  change Bracket 113846 (run 113590 256 (18422666845,18422675692)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket114102 : Bracket 114102 (18408757686,18408766572) := by
  have hr : runFast 113846 256 (18415864886,18415873753) = (18408757686,18408766572) := by decide +kernel
  have h := run_sound 256 vBracket113846
  change Bracket 114102 (run 113846 256 (18415864886,18415873753)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket114358 : Bracket 114358 (18401990500,18401999403) := by
  have hr : runFast 114102 256 (18408757686,18408766572) = (18401990500,18401999403) := by decide +kernel
  have h := run_sound 256 vBracket114102
  change Bracket 114358 (run 114102 256 (18408757686,18408766572)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket114614 : Bracket 114614 (18396205787,18396214707) := by
  have hr : runFast 114358 256 (18401990500,18401999403) = (18396205787,18396214707) := by decide +kernel
  have h := run_sound 256 vBracket114358
  change Bracket 114614 (run 114358 256 (18401990500,18401999403)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket114870 : Bracket 114870 (18388190740,18388199684) := by
  have hr : runFast 114614 256 (18396205787,18396214707) = (18388190740,18388199684) := by decide +kernel
  have h := run_sound 256 vBracket114614
  change Bracket 114870 (run 114614 256 (18396205787,18396214707)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket115126 : Bracket 115126 (18382115915,18382124877) := by
  have hr : runFast 114870 256 (18388190740,18388199684) = (18382115915,18382124877) := by decide +kernel
  have h := run_sound 256 vBracket114870
  change Bracket 115126 (run 114870 256 (18388190740,18388199684)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket115382 : Bracket 115382 (18374462045,18374471025) := by
  have hr : runFast 115126 256 (18382115915,18382124877) = (18374462045,18374471025) := by decide +kernel
  have h := run_sound 256 vBracket115126
  change Bracket 115382 (run 115126 256 (18382115915,18382124877)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket115638 : Bracket 115638 (18368101520,18368110511) := by
  have hr : runFast 115382 256 (18374462045,18374471025) = (18368101520,18368110511) := by decide +kernel
  have h := run_sound 256 vBracket115382
  change Bracket 115638 (run 115382 256 (18374462045,18374471025)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket115894 : Bracket 115894 (18358586108,18358595126) := by
  have hr : runFast 115638 256 (18368101520,18368110511) = (18358586108,18358595126) := by decide +kernel
  have h := run_sound 256 vBracket115638
  change Bracket 115894 (run 115638 256 (18368101520,18368110511)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket115990 : Bracket 115990 (18356052887,18356061912) := by
  have hr : runFast 115894 96 (18358586108,18358595126) = (18356052887,18356061912) := by decide +kernel
  have h := run_sound 96 vBracket115894
  change Bracket 115990 (run 115894 96 (18358586108,18358595126)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket115991 : Bracket 115991 (18356052887,18356061912) := by
  have hr : runFast 115990 1 (18356052887,18356061912) = (18356052887,18356061912) := by decide +kernel
  have h := run_sound 1 vBracket115990
  change Bracket 115991 (run 115990 1 (18356052887,18356061912)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket116247 : Bracket 116247 (18350047351,18350056392) := by
  have hr : runFast 115991 256 (18356052887,18356061912) = (18350047351,18350056392) := by decide +kernel
  have h := run_sound 256 vBracket115991
  change Bracket 116247 (run 115991 256 (18356052887,18356061912)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96

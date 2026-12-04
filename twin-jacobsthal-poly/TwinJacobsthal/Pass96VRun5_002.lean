import TwinJacobsthal.Pass96VRun5_001
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket20891 : Bracket 20891 (25218457540,25218459409) := by
  have hr : runFast 20890 1 (25218457540,25218459409) = (25218457540,25218459409) := by decide +kernel
  have h := run_sound 1 vBracket20890
  change Bracket 20891 (run 20890 1 (25218457540,25218459409)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket21147 : Bracket 21147 (25153726322,25153728215) := by
  have hr : runFast 20891 256 (25218457540,25218459409) = (25153726322,25153728215) := by decide +kernel
  have h := run_sound 256 vBracket20891
  change Bracket 21147 (run 20891 256 (25218457540,25218459409)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket21403 : Bracket 21403 (25089956789,25089958705) := by
  have hr : runFast 21147 256 (25153726322,25153728215) = (25089956789,25089958705) := by decide +kernel
  have h := run_sound 256 vBracket21147
  change Bracket 21403 (run 21147 256 (25153726322,25153728215)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket21659 : Bracket 21659 (25024807352,25024809291) := by
  have hr : runFast 21403 256 (25089956789,25089958705) = (25024807352,25024809291) := by decide +kernel
  have h := run_sound 256 vBracket21403
  change Bracket 21659 (run 21403 256 (25089956789,25089958705)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket21894 : Bracket 21894 (24967432258,24967434218) := by
  have hr : runFast 21659 235 (25024807352,25024809291) = (24967432258,24967434218) := by decide +kernel
  have h := run_sound 235 vBracket21659
  change Bracket 21894 (run 21659 235 (25024807352,25024809291)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket21895 : Bracket 21895 (24967432258,24967434218) := by
  have hr : runFast 21894 1 (24967432258,24967434218) = (24967432258,24967434218) := by decide +kernel
  have h := run_sound 1 vBracket21894
  change Bracket 21895 (run 21894 1 (24967432258,24967434218)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket22151 : Bracket 22151 (24906329781,24906331765) := by
  have hr : runFast 21895 256 (24967432258,24967434218) = (24906329781,24906331765) := by decide +kernel
  have h := run_sound 256 vBracket21895
  change Bracket 22151 (run 21895 256 (24967432258,24967434218)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket22407 : Bracket 22407 (24852718124,24852720130) := by
  have hr : runFast 22151 256 (24906329781,24906331765) = (24852718124,24852720130) := by decide +kernel
  have h := run_sound 256 vBracket22151
  change Bracket 22407 (run 22151 256 (24906329781,24906331765)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket22663 : Bracket 22663 (24799843147,24799845175) := by
  have hr : runFast 22407 256 (24852718124,24852720130) = (24799843147,24799845175) := by decide +kernel
  have h := run_sound 256 vBracket22407
  change Bracket 22663 (run 22407 256 (24852718124,24852720130)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket22919 : Bracket 22919 (24743288236,24743290284) := by
  have hr : runFast 22663 256 (24799843147,24799845175) = (24743288236,24743290284) := by decide +kernel
  have h := run_sound 256 vBracket22663
  change Bracket 22919 (run 22663 256 (24799843147,24799845175)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket23020 : Bracket 23020 (24721754688,24721756745) := by
  have hr : runFast 22919 101 (24743288236,24743290284) = (24721754688,24721756745) := by decide +kernel
  have h := run_sound 101 vBracket22919
  change Bracket 23020 (run 22919 101 (24743288236,24743290284)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket23021 : Bracket 23021 (24721754688,24721756745) := by
  have hr : runFast 23020 1 (24721754688,24721756745) = (24721754688,24721756745) := by decide +kernel
  have h := run_sound 1 vBracket23020
  change Bracket 23021 (run 23020 1 (24721754688,24721756745)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96

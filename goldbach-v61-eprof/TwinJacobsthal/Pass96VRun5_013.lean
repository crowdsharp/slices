import TwinJacobsthal.Pass96VRun5_012
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket48576 : Bracket 48576 (21433945842,21433949885) := by
  have hr : runFast 48320 256 (21456073501,21456077523) = (21433945842,21433949885) := by decide +kernel
  have h := run_sound 256 vBracket48320
  change Bracket 48576 (run 48320 256 (21456073501,21456077523)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket48832 : Bracket 48832 (21411958399,21411962462) := by
  have hr : runFast 48576 256 (21433945842,21433949885) = (21411958399,21411962462) := by decide +kernel
  have h := run_sound 256 vBracket48576
  change Bracket 48832 (run 48576 256 (21433945842,21433949885)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket48907 : Bracket 48907 (21405824905,21405828971) := by
  have hr : runFast 48832 75 (21411958399,21411962462) = (21405824905,21405828971) := by decide +kernel
  have h := run_sound 75 vBracket48832
  change Bracket 48907 (run 48832 75 (21411958399,21411962462)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket48908 : Bracket 48908 (21404949536,21404953603) := by
  have hr : runFast 48907 1 (21405824905,21405828971) = (21404949536,21404953603) := by decide +kernel
  have h := run_sound 1 vBracket48907
  change Bracket 48908 (run 48907 1 (21405824905,21405828971)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket49164 : Bracket 49164 (21385756608,21385760693) := by
  have hr : runFast 48908 256 (21404949536,21404953603) = (21385756608,21385760693) := by decide +kernel
  have h := run_sound 256 vBracket48908
  change Bracket 49164 (run 48908 256 (21404949536,21404953603)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket49420 : Bracket 49420 (21363206554,21363210656) := by
  have hr : runFast 49164 256 (21385756608,21385760693) = (21363206554,21363210656) := by decide +kernel
  have h := run_sound 256 vBracket49164
  change Bracket 49420 (run 49164 256 (21385756608,21385760693)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket49676 : Bracket 49676 (21342520786,21342524906) := by
  have hr : runFast 49420 256 (21363206554,21363210656) = (21342520786,21342524906) := by decide +kernel
  have h := run_sound 256 vBracket49420
  change Bracket 49676 (run 49420 256 (21363206554,21363210656)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket49932 : Bracket 49932 (21321961429,21321965570) := by
  have hr : runFast 49676 256 (21342520786,21342524906) = (21321961429,21321965570) := by decide +kernel
  have h := run_sound 256 vBracket49676
  change Bracket 49932 (run 49676 256 (21342520786,21342524906)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket50188 : Bracket 50188 (21298973921,21298978088) := by
  have hr : runFast 49932 256 (21321961429,21321965570) = (21298973921,21298978088) := by decide +kernel
  have h := run_sound 256 vBracket49932
  change Bracket 50188 (run 49932 256 (21321961429,21321965570)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket50444 : Bracket 50444 (21279513569,21279517755) := by
  have hr : runFast 50188 256 (21298973921,21298978088) = (21279513569,21279517755) := by decide +kernel
  have h := run_sound 256 vBracket50188
  change Bracket 50444 (run 50188 256 (21298973921,21298978088)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket50700 : Bracket 50700 (21262687659,21262691863) := by
  have hr : runFast 50444 256 (21279513569,21279517755) = (21262687659,21262691863) := by decide +kernel
  have h := run_sound 256 vBracket50444
  change Bracket 50700 (run 50444 256 (21279513569,21279517755)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket50956 : Bracket 50956 (21245126089,21245130312) := by
  have hr : runFast 50700 256 (21262687659,21262691863) = (21245126089,21245130312) := by decide +kernel
  have h := run_sound 256 vBracket50700
  change Bracket 50956 (run 50700 256 (21262687659,21262691863)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96

import TwinJacobsthal.Pass96VRun6_010
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket96728 : Bracket 96728 (18937912227,18937919849) := by
  have hr : runFast 96472 256 (18944972414,18944980020) = (18937912227,18937919849) := by decide +kernel
  have h := run_sound 256 vBracket96472
  change Bracket 96728 (run 96472 256 (18944972414,18944980020)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket96984 : Bracket 96984 (18928136446,18928144088) := by
  have hr : runFast 96728 256 (18937912227,18937919849) = (18928136446,18928144088) := by decide +kernel
  have h := run_sound 256 vBracket96728
  change Bracket 96984 (run 96728 256 (18937912227,18937919849)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket97240 : Bracket 97240 (18919951163,18919958823) := by
  have hr : runFast 96984 256 (18928136446,18928144088) = (18919951163,18919958823) := by decide +kernel
  have h := run_sound 256 vBracket96984
  change Bracket 97240 (run 96984 256 (18928136446,18928144088)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket97496 : Bracket 97496 (18912568760,18912576435) := by
  have hr : runFast 97240 256 (18919951163,18919958823) = (18912568760,18912576435) := by decide +kernel
  have h := run_sound 256 vBracket97240
  change Bracket 97496 (run 97240 256 (18919951163,18919958823)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket97752 : Bracket 97752 (18904431343,18904439038) := by
  have hr : runFast 97496 256 (18912568760,18912576435) = (18904431343,18904439038) := by decide +kernel
  have h := run_sound 256 vBracket97496
  change Bracket 97752 (run 97496 256 (18912568760,18912576435)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket98008 : Bracket 98008 (18895548412,18895556128) := by
  have hr : runFast 97752 256 (18904431343,18904439038) = (18895548412,18895556128) := by decide +kernel
  have h := run_sound 256 vBracket97752
  change Bracket 98008 (run 97752 256 (18904431343,18904439038)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket98264 : Bracket 98264 (18888617470,18888625201) := by
  have hr : runFast 98008 256 (18895548412,18895556128) = (18888617470,18888625201) := by decide +kernel
  have h := run_sound 256 vBracket98008
  change Bracket 98264 (run 98008 256 (18895548412,18895556128)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket98520 : Bracket 98520 (18879021837,18879029592) := by
  have hr : runFast 98264 256 (18888617470,18888625201) = (18879021837,18879029592) := by decide +kernel
  have h := run_sound 256 vBracket98264
  change Bracket 98520 (run 98264 256 (18888617470,18888625201)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket98776 : Bracket 98776 (18871368461,18871376236) := by
  have hr : runFast 98520 256 (18879021837,18879029592) = (18871368461,18871376236) := by decide +kernel
  have h := run_sound 256 vBracket98520
  change Bracket 98776 (run 98520 256 (18879021837,18879029592)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket98965 : Bracket 98965 (18863354570,18863362361) := by
  have hr : runFast 98776 189 (18871368461,18871376236) = (18863354570,18863362361) := by decide +kernel
  have h := run_sound 189 vBracket98776
  change Bracket 98965 (run 98776 189 (18871368461,18871376236)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket98966 : Bracket 98966 (18863354570,18863362361) := by
  have hr : runFast 98965 1 (18863354570,18863362361) = (18863354570,18863362361) := by decide +kernel
  have h := run_sound 1 vBracket98965
  change Bracket 98966 (run 98965 1 (18863354570,18863362361)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket99222 : Bracket 99222 (18854980064,18854987871) := by
  have hr : runFast 98966 256 (18863354570,18863362361) = (18854980064,18854987871) := by decide +kernel
  have h := run_sound 256 vBracket98966
  change Bracket 99222 (run 98966 256 (18863354570,18863362361)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96

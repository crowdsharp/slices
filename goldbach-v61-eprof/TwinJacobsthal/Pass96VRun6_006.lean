import TwinJacobsthal.Pass96VRun6_005
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket82493 : Bracket 82493 (19472851997,19472858576) := by
  have hr : runFast 82237 256 (19482784186,19482790750) = (19472851997,19472858576) := by decide +kernel
  have h := run_sound 256 vBracket82237
  change Bracket 82493 (run 82237 256 (19482784186,19482790750)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket82749 : Bracket 82749 (19462011211,19462017810) := by
  have hr : runFast 82493 256 (19472851997,19472858576) = (19462011211,19462017810) := by decide +kernel
  have h := run_sound 256 vBracket82493
  change Bracket 82749 (run 82493 256 (19472851997,19472858576)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket83005 : Bracket 83005 (19452148963,19452155582) := by
  have hr : runFast 82749 256 (19462011211,19462017810) = (19452148963,19452155582) := by decide +kernel
  have h := run_sound 256 vBracket82749
  change Bracket 83005 (run 82749 256 (19462011211,19462017810)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket83261 : Bracket 83261 (19441857061,19441863697) := by
  have hr : runFast 83005 256 (19452148963,19452155582) = (19441857061,19441863697) := by decide +kernel
  have h := run_sound 256 vBracket83005
  change Bracket 83261 (run 83005 256 (19452148963,19452155582)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket83517 : Bracket 83517 (19431135086,19431141741) := by
  have hr : runFast 83261 256 (19441857061,19441863697) = (19431135086,19431141741) := by decide +kernel
  have h := run_sound 256 vBracket83261
  change Bracket 83517 (run 83261 256 (19441857061,19441863697)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket83773 : Bracket 83773 (19421844167,19421850840) := by
  have hr : runFast 83517 256 (19431135086,19431141741) = (19421844167,19421850840) := by decide +kernel
  have h := run_sound 256 vBracket83517
  change Bracket 83773 (run 83517 256 (19431135086,19431141741)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket84029 : Bracket 84029 (19412586142,19412592830) := by
  have hr : runFast 83773 256 (19421844167,19421850840) = (19412586142,19412592830) := by decide +kernel
  have h := run_sound 256 vBracket83773
  change Bracket 84029 (run 83773 256 (19421844167,19421850840)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket84285 : Bracket 84285 (19401977863,19401984568) := by
  have hr : runFast 84029 256 (19412586142,19412592830) = (19401977863,19401984568) := by decide +kernel
  have h := run_sound 256 vBracket84029
  change Bracket 84285 (run 84029 256 (19412586142,19412592830)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket84541 : Bracket 84541 (19389571083,19389577814) := by
  have hr : runFast 84285 256 (19401977863,19401984568) = (19389571083,19389577814) := by decide +kernel
  have h := run_sound 256 vBracket84285
  change Bracket 84541 (run 84285 256 (19401977863,19401984568)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket84688 : Bracket 84688 (19385447072,19385453811) := by
  have hr : runFast 84541 147 (19389571083,19389577814) = (19385447072,19385453811) := by decide +kernel
  have h := run_sound 147 vBracket84541
  change Bracket 84688 (run 84541 147 (19389571083,19389577814)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket84689 : Bracket 84689 (19385447072,19385453811) := by
  have hr : runFast 84688 1 (19385447072,19385453811) = (19385447072,19385453811) := by decide +kernel
  have h := run_sound 1 vBracket84688
  change Bracket 84689 (run 84688 1 (19385447072,19385453811)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket84945 : Bracket 84945 (19376304034,19376310789) := by
  have hr : runFast 84689 256 (19385447072,19385453811) = (19376304034,19376310789) := by decide +kernel
  have h := run_sound 256 vBracket84689
  change Bracket 84945 (run 84689 256 (19385447072,19385453811)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96

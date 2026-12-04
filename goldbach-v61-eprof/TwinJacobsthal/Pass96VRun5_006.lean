import TwinJacobsthal.Pass96VRun5_005
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket30624 : Bracket 30624 (23391836320,23391838983) := by
  have hr : runFast 30368 256 (23422543463,23422546109) = (23391836320,23391838983) := by decide +kernel
  have h := run_sound 256 vBracket30368
  change Bracket 30624 (run 30368 256 (23422543463,23422546109)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket30880 : Bracket 30880 (23349279565,23349282248) := by
  have hr : runFast 30624 256 (23391836320,23391838983) = (23349279565,23349282248) := by decide +kernel
  have h := run_sound 256 vBracket30624
  change Bracket 30880 (run 30624 256 (23391836320,23391838983)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket31129 : Bracket 31129 (23316168472,23316171174) := by
  have hr : runFast 30880 249 (23349279565,23349282248) = (23316168472,23316171174) := by decide +kernel
  have h := run_sound 249 vBracket30880
  change Bracket 31129 (run 30880 249 (23349279565,23349282248)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket31130 : Bracket 31130 (23316168472,23316171174) := by
  have hr : runFast 31129 1 (23316168472,23316171174) = (23316168472,23316171174) := by decide +kernel
  have h := run_sound 1 vBracket31129
  change Bracket 31130 (run 31129 1 (23316168472,23316171174)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket31386 : Bracket 31386 (23272924328,23272927055) := by
  have hr : runFast 31130 256 (23316168472,23316171174) = (23272924328,23272927055) := by decide +kernel
  have h := run_sound 256 vBracket31130
  change Bracket 31386 (run 31130 256 (23316168472,23316171174)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket31642 : Bracket 31642 (23241924759,23241927501) := by
  have hr : runFast 31386 256 (23272924328,23272927055) = (23241924759,23241927501) := by decide +kernel
  have h := run_sound 256 vBracket31386
  change Bracket 31642 (run 31386 256 (23272924328,23272927055)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket31898 : Bracket 31898 (23206822158,23206824917) := by
  have hr : runFast 31642 256 (23241924759,23241927501) = (23206822158,23206824917) := by decide +kernel
  have h := run_sound 256 vBracket31642
  change Bracket 31898 (run 31642 256 (23241924759,23241927501)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket32154 : Bracket 32154 (23173530661,23173533438) := by
  have hr : runFast 31898 256 (23206822158,23206824917) = (23173530661,23173533438) := by decide +kernel
  have h := run_sound 256 vBracket31898
  change Bracket 32154 (run 31898 256 (23206822158,23206824917)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket32410 : Bracket 32410 (23133371195,23133373996) := by
  have hr : runFast 32154 256 (23173530661,23173533438) = (23133371195,23133373996) := by decide +kernel
  have h := run_sound 256 vBracket32154
  change Bracket 32410 (run 32154 256 (23173530661,23173533438)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket32653 : Bracket 32653 (23094997998,23095000821) := by
  have hr : runFast 32410 243 (23133371195,23133373996) = (23094997998,23095000821) := by decide +kernel
  have h := run_sound 243 vBracket32410
  change Bracket 32653 (run 32410 243 (23133371195,23133373996)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket32654 : Bracket 32654 (23093583426,23093586250) := by
  have hr : runFast 32653 1 (23094997998,23095000821) = (23093583426,23093586250) := by decide +kernel
  have h := run_sound 1 vBracket32653
  change Bracket 32654 (run 32653 1 (23094997998,23095000821)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket32910 : Bracket 32910 (23064018223,23064021067) := by
  have hr : runFast 32654 256 (23093583426,23093586250) = (23064018223,23064021067) := by decide +kernel
  have h := run_sound 256 vBracket32654
  change Bracket 32910 (run 32654 256 (23093583426,23093586250)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96

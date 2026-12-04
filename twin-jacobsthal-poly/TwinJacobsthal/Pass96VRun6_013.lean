import TwinJacobsthal.Pass96VRun6_012
import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket102550 : Bracket 102550 (18745067901,18745075962) := by
  have hr : runFast 102294 256 (18753122008,18753130051) = (18745067901,18745075962) := by decide +kernel
  have h := run_sound 256 vBracket102294
  change Bracket 102550 (run 102294 256 (18753122008,18753130051)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket102806 : Bracket 102806 (18737765826,18737773902) := by
  have hr : runFast 102550 256 (18745067901,18745075962) = (18737765826,18737773902) := by decide +kernel
  have h := run_sound 256 vBracket102550
  change Bracket 102806 (run 102550 256 (18745067901,18745075962)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket103062 : Bracket 103062 (18731213022,18731221114) := by
  have hr : runFast 102806 256 (18737765826,18737773902) = (18731213022,18731221114) := by decide +kernel
  have h := run_sound 256 vBracket102806
  change Bracket 103062 (run 102806 256 (18737765826,18737773902)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket103318 : Bracket 103318 (18724677662,18724685772) := by
  have hr : runFast 103062 256 (18731213022,18731221114) = (18724677662,18724685772) := by decide +kernel
  have h := run_sound 256 vBracket103062
  change Bracket 103318 (run 103062 256 (18731213022,18731221114)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket103574 : Bracket 103574 (18716715120,18716723241) := by
  have hr : runFast 103318 256 (18724677662,18724685772) = (18716715120,18716723241) := by decide +kernel
  have h := run_sound 256 vBracket103318
  change Bracket 103574 (run 103318 256 (18724677662,18724685772)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket103830 : Bracket 103830 (18709856938,18709865073) := by
  have hr : runFast 103574 256 (18716715120,18716723241) = (18709856938,18709865073) := by decide +kernel
  have h := run_sound 256 vBracket103574
  change Bracket 103830 (run 103574 256 (18716715120,18716723241)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket104086 : Bracket 104086 (18701220151,18701228304) := by
  have hr : runFast 103830 256 (18709856938,18709865073) = (18701220151,18701228304) := by decide +kernel
  have h := run_sound 256 vBracket103830
  change Bracket 104086 (run 103830 256 (18709856938,18709865073)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket104342 : Bracket 104342 (18692607677,18692615850) := by
  have hr : runFast 104086 256 (18701220151,18701228304) = (18692607677,18692615850) := by decide +kernel
  have h := run_sound 256 vBracket104086
  change Bracket 104342 (run 104086 256 (18701220151,18701228304)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket104351 : Bracket 104351 (18692249399,18692257573) := by
  have hr : runFast 104342 9 (18692607677,18692615850) = (18692249399,18692257573) := by decide +kernel
  have h := run_sound 9 vBracket104342
  change Bracket 104351 (run 104342 9 (18692607677,18692615850)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket104352 : Bracket 104352 (18692249399,18692257573) := by
  have hr : runFast 104351 1 (18692249399,18692257573) = (18692249399,18692257573) := by decide +kernel
  have h := run_sound 1 vBracket104351
  change Bracket 104352 (run 104351 1 (18692249399,18692257573)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket104608 : Bracket 104608 (18684737344,18684745538) := by
  have hr : runFast 104352 256 (18692249399,18692257573) = (18684737344,18684745538) := by decide +kernel
  have h := run_sound 256 vBracket104352
  change Bracket 104608 (run 104352 256 (18692249399,18692257573)) at h
  rwa [← runFast_eq,hr] at h

theorem vBracket104864 : Bracket 104864 (18675462907,18675471121) := by
  have hr : runFast 104608 256 (18684737344,18684745538) = (18675462907,18675471121) := by decide +kernel
  have h := run_sound 256 vBracket104608
  change Bracket 104864 (run 104608 256 (18684737344,18684745538)) at h
  rwa [← runFast_eq,hr] at h


end TwinJacobsthal.Pass96

import TwinJacobsthal.Pass96VCells

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vBracket19 : Bracket 19 (261797026502,261797026505) := by
  have hr : run 0 19 (1000000000000,1000000000000) = (261797026502,261797026505) := by decide +kernel
  have h := run_sound 19 bracket_zero
  change Bracket 19 (run 0 19 (1000000000000,1000000000000)) at h
  rwa [hr] at h

theorem vBracket22 : Bracket 22 (234239444764,234239444768) := by
  have hr : run 19 3 (261797026502,261797026505) = (234239444764,234239444768) := by decide +kernel
  have h := run_sound 3 vBracket19
  change Bracket 22 (run 19 3 (261797026502,261797026505)) at h
  rwa [hr] at h

theorem vBracket23 : Bracket 23 (234239444764,234239444768) := by
  have hr : run 22 1 (234239444764,234239444768) = (234239444764,234239444768) := by decide +kernel
  have h := run_sound 1 vBracket22
  change Bracket 23 (run 22 1 (234239444764,234239444768)) at h
  rwa [hr] at h

theorem vBracket26 : Bracket 26 (213870797393,213870797397) := by
  have hr : run 23 3 (234239444764,234239444768) = (213870797393,213870797397) := by decide +kernel
  have h := run_sound 3 vBracket23
  change Bracket 26 (run 23 3 (234239444764,234239444768)) at h
  rwa [hr] at h

theorem vBracket27 : Bracket 27 (213870797393,213870797397) := by
  have hr : run 26 1 (213870797393,213870797397) = (213870797393,213870797397) := by decide +kernel
  have h := run_sound 1 vBracket26
  change Bracket 27 (run 26 1 (213870797393,213870797397)) at h
  rwa [hr] at h

theorem vBracket30 : Bracket 30 (199121087227,199121087232) := by
  have hr : run 27 3 (213870797393,213870797397) = (199121087227,199121087232) := by decide +kernel
  have h := run_sound 3 vBracket27
  change Bracket 30 (run 27 3 (213870797393,213870797397)) at h
  rwa [hr] at h

theorem vBracket31 : Bracket 31 (199121087227,199121087232) := by
  have hr : run 30 1 (199121087227,199121087232) = (199121087227,199121087232) := by decide +kernel
  have h := run_sound 1 vBracket30
  change Bracket 31 (run 30 1 (199121087227,199121087232)) at h
  rwa [hr] at h

theorem vBracket35 : Bracket 35 (186274565470,186274565476) := by
  have hr : run 31 4 (199121087227,199121087232) = (186274565470,186274565476) := by decide +kernel
  have h := run_sound 4 vBracket31
  change Bracket 35 (run 31 4 (199121087227,199121087232)) at h
  rwa [hr] at h

theorem vBracket36 : Bracket 36 (186274565470,186274565476) := by
  have hr : run 35 1 (186274565470,186274565476) = (186274565470,186274565476) := by decide +kernel
  have h := run_sound 1 vBracket35
  change Bracket 36 (run 35 1 (186274565470,186274565476)) at h
  rwa [hr] at h

theorem vBracket39 : Bracket 39 (176205670039,176205670045) := by
  have hr : run 36 3 (186274565470,186274565476) = (176205670039,176205670045) := by decide +kernel
  have h := run_sound 3 vBracket36
  change Bracket 39 (run 36 3 (186274565470,186274565476)) at h
  rwa [hr] at h

theorem vBracket40 : Bracket 40 (176205670039,176205670045) := by
  have hr : run 39 1 (176205670039,176205670045) = (176205670039,176205670045) := by decide +kernel
  have h := run_sound 1 vBracket39
  change Bracket 40 (run 39 1 (176205670039,176205670045)) at h
  rwa [hr] at h

theorem vBracket43 : Bracket 43 (167610271500,167610271507) := by
  have hr : run 40 3 (176205670039,176205670045) = (167610271500,167610271507) := by decide +kernel
  have h := run_sound 3 vBracket40
  change Bracket 43 (run 40 3 (176205670039,176205670045)) at h
  rwa [hr] at h


end TwinJacobsthal.Pass96

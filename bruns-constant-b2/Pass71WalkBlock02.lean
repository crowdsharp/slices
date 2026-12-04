import Pass71Walk
import Pass71Count016
import Pass71Count017
import Pass71Count018
import Pass71Count019
import Pass71Count020
import Pass71Count021
import Pass71Count022
import Pass71Count023

namespace TwinBrunSieve.Certificate71.Direct
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def chunks16 : List (Nat × Nat) := [(256, mask016_0), (256, mask016_1), (256, mask016_2), (256, mask016_3), (256, mask016_4), (256, mask016_5), (256, mask016_6), (256, mask016_7), (256, mask016_8), (256, mask016_9), (256, mask016_10), (256, mask016_11), (256, mask016_12), (256, mask016_13), (256, mask016_14), (256, mask016_15), (256, mask016_16), (249, mask016_17)]
theorem walkCheck16 : walk 294483 chunks16 = (303685,722) := by decide +kernel

def chunks17 : List (Nat × Nat) := [(256, mask017_0), (256, mask017_1), (256, mask017_2), (256, mask017_3), (256, mask017_4), (256, mask017_5), (256, mask017_6), (256, mask017_7), (256, mask017_8), (256, mask017_9), (256, mask017_10), (256, mask017_11), (256, mask017_12), (256, mask017_13), (256, mask017_14), (256, mask017_15), (256, mask017_16), (256, mask017_17), (137, mask017_18)]
theorem walkCheck17 : walk 303685 chunks17 = (313175,750) := by decide +kernel

def chunks18 : List (Nat × Nat) := [(256, mask018_0), (256, mask018_1), (256, mask018_2), (256, mask018_3), (256, mask018_4), (256, mask018_5), (256, mask018_6), (256, mask018_7), (256, mask018_8), (256, mask018_9), (256, mask018_10), (256, mask018_11), (256, mask018_12), (256, mask018_13), (256, mask018_14), (256, mask018_15), (256, mask018_16), (256, mask018_17), (256, mask018_18), (29, mask018_19)]
theorem walkCheck18 : walk 313175 chunks18 = (322961,796) := by decide +kernel

def chunks19 : List (Nat × Nat) := [(256, mask019_0), (256, mask019_1), (256, mask019_2), (256, mask019_3), (256, mask019_4), (256, mask019_5), (256, mask019_6), (256, mask019_7), (256, mask019_8), (256, mask019_9), (256, mask019_10), (256, mask019_11), (256, mask019_12), (256, mask019_13), (256, mask019_14), (256, mask019_15), (256, mask019_16), (256, mask019_17), (256, mask019_18), (182, mask019_19)]
theorem walkCheck19 : walk 322961 chunks19 = (333053,800) := by decide +kernel

def chunks20 : List (Nat × Nat) := [(256, mask020_0), (256, mask020_1), (256, mask020_2), (256, mask020_3), (256, mask020_4), (256, mask020_5), (256, mask020_6), (256, mask020_7), (256, mask020_8), (256, mask020_9), (256, mask020_10), (256, mask020_11), (256, mask020_12), (256, mask020_13), (256, mask020_14), (256, mask020_15), (256, mask020_16), (256, mask020_17), (256, mask020_18), (256, mask020_19), (83, mask020_20)]
theorem walkCheck20 : walk 333053 chunks20 = (343459,813) := by decide +kernel

def chunks21 : List (Nat × Nat) := [(256, mask021_0), (256, mask021_1), (256, mask021_2), (256, mask021_3), (256, mask021_4), (256, mask021_5), (256, mask021_6), (256, mask021_7), (256, mask021_8), (256, mask021_9), (256, mask021_10), (256, mask021_11), (256, mask021_12), (256, mask021_13), (256, mask021_14), (256, mask021_15), (256, mask021_16), (256, mask021_17), (256, mask021_18), (256, mask021_19), (246, mask021_20)]
theorem walkCheck21 : walk 343459 chunks21 = (354191,852) := by decide +kernel

def chunks22 : List (Nat × Nat) := [(256, mask022_0), (256, mask022_1), (256, mask022_2), (256, mask022_3), (256, mask022_4), (256, mask022_5), (256, mask022_6), (256, mask022_7), (256, mask022_8), (256, mask022_9), (256, mask022_10), (256, mask022_11), (256, mask022_12), (256, mask022_13), (256, mask022_14), (256, mask022_15), (256, mask022_16), (256, mask022_17), (256, mask022_18), (256, mask022_19), (256, mask022_20), (158, mask022_21)]
theorem walkCheck22 : walk 354191 chunks22 = (365259,853) := by decide +kernel

def chunks23 : List (Nat × Nat) := [(256, mask023_0), (256, mask023_1), (256, mask023_2), (256, mask023_3), (256, mask023_4), (256, mask023_5), (256, mask023_6), (256, mask023_7), (256, mask023_8), (256, mask023_9), (256, mask023_10), (256, mask023_11), (256, mask023_12), (256, mask023_13), (256, mask023_14), (256, mask023_15), (256, mask023_16), (256, mask023_17), (256, mask023_18), (256, mask023_19), (256, mask023_20), (256, mask023_21), (75, mask023_22)]
theorem walkCheck23 : walk 365259 chunks23 = (376673,877) := by decide +kernel

end TwinBrunSieve.Certificate71.Direct

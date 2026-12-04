import Pass71Walk
import Pass71Count008
import Pass71Count009
import Pass71Count010
import Pass71Count011
import Pass71Count012
import Pass71Count013
import Pass71Count014
import Pass71Count015

namespace TwinBrunSieve.Certificate71.Direct
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def chunks8 : List (Nat × Nat) := [(256, mask008_0), (256, mask008_1), (256, mask008_2), (256, mask008_3), (256, mask008_4), (256, mask008_5), (256, mask008_6), (256, mask008_7), (256, mask008_8), (256, mask008_9), (256, mask008_10), (256, mask008_11), (256, mask008_12), (256, mask008_13), (13, mask008_14)]
theorem walkCheck8 : walk 230231 chunks8 = (237425,560) := by decide +kernel

def chunks9 : List (Nat × Nat) := [(256, mask009_0), (256, mask009_1), (256, mask009_2), (256, mask009_3), (256, mask009_4), (256, mask009_5), (256, mask009_6), (256, mask009_7), (256, mask009_8), (256, mask009_9), (256, mask009_10), (256, mask009_11), (256, mask009_12), (256, mask009_13), (125, mask009_14)]
theorem walkCheck9 : walk 237425 chunks9 = (244843,605) := by decide +kernel

def chunks10 : List (Nat × Nat) := [(256, mask010_0), (256, mask010_1), (256, mask010_2), (256, mask010_3), (256, mask010_4), (256, mask010_5), (256, mask010_6), (256, mask010_7), (256, mask010_8), (256, mask010_9), (256, mask010_10), (256, mask010_11), (256, mask010_12), (256, mask010_13), (241, mask010_14)]
theorem walkCheck10 : walk 244843 chunks10 = (252493,621) := by decide +kernel

def chunks11 : List (Nat × Nat) := [(256, mask011_0), (256, mask011_1), (256, mask011_2), (256, mask011_3), (256, mask011_4), (256, mask011_5), (256, mask011_6), (256, mask011_7), (256, mask011_8), (256, mask011_9), (256, mask011_10), (256, mask011_11), (256, mask011_12), (256, mask011_13), (256, mask011_14), (105, mask011_15)]
theorem walkCheck11 : walk 252493 chunks11 = (260383,619) := by decide +kernel

def chunks12 : List (Nat × Nat) := [(256, mask012_0), (256, mask012_1), (256, mask012_2), (256, mask012_3), (256, mask012_4), (256, mask012_5), (256, mask012_6), (256, mask012_7), (256, mask012_8), (256, mask012_9), (256, mask012_10), (256, mask012_11), (256, mask012_12), (256, mask012_13), (256, mask012_14), (228, mask012_15)]
theorem walkCheck12 : walk 260383 chunks12 = (268519,659) := by decide +kernel

def chunks13 : List (Nat × Nat) := [(256, mask013_0), (256, mask013_1), (256, mask013_2), (256, mask013_3), (256, mask013_4), (256, mask013_5), (256, mask013_6), (256, mask013_7), (256, mask013_8), (256, mask013_9), (256, mask013_10), (256, mask013_11), (256, mask013_12), (256, mask013_13), (256, mask013_14), (256, mask013_15), (99, mask013_16)]
theorem walkCheck13 : walk 268519 chunks13 = (276909,676) := by decide +kernel

def chunks14 : List (Nat × Nat) := [(256, mask014_0), (256, mask014_1), (256, mask014_2), (256, mask014_3), (256, mask014_4), (256, mask014_5), (256, mask014_6), (256, mask014_7), (256, mask014_8), (256, mask014_9), (256, mask014_10), (256, mask014_11), (256, mask014_12), (256, mask014_13), (256, mask014_14), (256, mask014_15), (230, mask014_16)]
theorem walkCheck14 : walk 276909 chunks14 = (285561,689) := by decide +kernel

def chunks15 : List (Nat × Nat) := [(256, mask015_0), (256, mask015_1), (256, mask015_2), (256, mask015_3), (256, mask015_4), (256, mask015_5), (256, mask015_6), (256, mask015_7), (256, mask015_8), (256, mask015_9), (256, mask015_10), (256, mask015_11), (256, mask015_12), (256, mask015_13), (256, mask015_14), (256, mask015_15), (256, mask015_16), (109, mask015_17)]
theorem walkCheck15 : walk 285561 chunks15 = (294483,690) := by decide +kernel

end TwinBrunSieve.Certificate71.Direct

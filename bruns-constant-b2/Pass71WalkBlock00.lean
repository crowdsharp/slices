import Pass71Walk
import Pass71Count000
import Pass71Count001
import Pass71Count002
import Pass71Count003
import Pass71Count004
import Pass71Count005
import Pass71Count006
import Pass71Count007

namespace TwinBrunSieve.Certificate71.Direct
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def chunks0 : List (Nat × Nat) := [(256, mask000_0), (256, mask000_1), (256, mask000_2), (256, mask000_3), (256, mask000_4), (256, mask000_5), (256, mask000_6), (256, mask000_7), (256, mask000_8), (256, mask000_9), (252, mask000_10)]
theorem walkCheck0 : walk 179999 chunks0 = (185623,457) := by decide +kernel

def chunks1 : List (Nat × Nat) := [(256, mask001_0), (256, mask001_1), (256, mask001_2), (256, mask001_3), (256, mask001_4), (256, mask001_5), (256, mask001_6), (256, mask001_7), (256, mask001_8), (256, mask001_9), (256, mask001_10), (84, mask001_11)]
theorem walkCheck1 : walk 185623 chunks1 = (191423,475) := by decide +kernel

def chunks2 : List (Nat × Nat) := [(256, mask002_0), (256, mask002_1), (256, mask002_2), (256, mask002_3), (256, mask002_4), (256, mask002_5), (256, mask002_6), (256, mask002_7), (256, mask002_8), (256, mask002_9), (256, mask002_10), (174, mask002_11)]
theorem walkCheck2 : walk 191423 chunks2 = (197403,499) := by decide +kernel

def chunks3 : List (Nat × Nat) := [(256, mask003_0), (256, mask003_1), (256, mask003_2), (256, mask003_3), (256, mask003_4), (256, mask003_5), (256, mask003_6), (256, mask003_7), (256, mask003_8), (256, mask003_9), (256, mask003_10), (256, mask003_11), (12, mask003_12)]
theorem walkCheck3 : walk 197403 chunks3 = (203571,497) := by decide +kernel

def chunks4 : List (Nat × Nat) := [(256, mask004_0), (256, mask004_1), (256, mask004_2), (256, mask004_3), (256, mask004_4), (256, mask004_5), (256, mask004_6), (256, mask004_7), (256, mask004_8), (256, mask004_9), (256, mask004_10), (256, mask004_11), (108, mask004_12)]
theorem walkCheck4 : walk 203571 chunks4 = (209931,530) := by decide +kernel

def chunks5 : List (Nat × Nat) := [(256, mask005_0), (256, mask005_1), (256, mask005_2), (256, mask005_3), (256, mask005_4), (256, mask005_5), (256, mask005_6), (256, mask005_7), (256, mask005_8), (256, mask005_9), (256, mask005_10), (256, mask005_11), (208, mask005_12)]
theorem walkCheck5 : walk 209931 chunks5 = (216491,521) := by decide +kernel

def chunks6 : List (Nat × Nat) := [(256, mask006_0), (256, mask006_1), (256, mask006_2), (256, mask006_3), (256, mask006_4), (256, mask006_5), (256, mask006_6), (256, mask006_7), (256, mask006_8), (256, mask006_9), (256, mask006_10), (256, mask006_11), (256, mask006_12), (54, mask006_13)]
theorem walkCheck6 : walk 216491 chunks6 = (223255,559) := by decide +kernel

def chunks7 : List (Nat × Nat) := [(256, mask007_0), (256, mask007_1), (256, mask007_2), (256, mask007_3), (256, mask007_4), (256, mask007_5), (256, mask007_6), (256, mask007_7), (256, mask007_8), (256, mask007_9), (256, mask007_10), (256, mask007_11), (256, mask007_12), (160, mask007_13)]
theorem walkCheck7 : walk 223255 chunks7 = (230231,577) := by decide +kernel

end TwinBrunSieve.Certificate71.Direct

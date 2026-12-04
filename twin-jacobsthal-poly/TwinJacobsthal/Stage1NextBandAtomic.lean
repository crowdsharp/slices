import Init
import TwinJacobsthal.Stage1FirstBandAtomicData
import TwinJacobsthal.Stage1AtomicSliceExtension
import TwinJacobsthal.Stage1AtomicExactLevel
import TwinJacobsthal.Stage1AtomicDensityInteger
import TwinJacobsthal.CheckedProofReplayO102

/- The declarations below were recovered from a Lean 4.19.0 object. Lean rechecks each proof term. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-
TwinJacobsthal.Stage1.NextBandAtomic
-/
run_cmd Lean.Elab.Command.liftCoreM (TwinJacobsthal.CheckedProofReplay.restore
"[[[2,[\"Nat\"],[]],[1,[0]],[5,[\"q\"],0,1,0],[2,[\"Exists\"],[[1,[0]]]],[2,[\"TwinJacobsthal\",\"Stage1\",\"AtomicGridRow\"],[]],[3,3,4],[2,[\"And\"],[]],[2,[\"TwinJacobsthal\",\"Stage1\",\"AtomicGridRow\",\"Certified\"],[]],[0,1],[3,7,8],[0,2],[3,9,10],[3,6,11],[0,0],[3,7,13],[3,14,10],[3,6,15],[2,[\"LE\",\"le\"],[[0]]],[2,[\"Rat\"],[]],[3,17,18],[2,[\"Rat\",\"instLE\"],[]],[3,19,20],[2,[\"HMul\",\"hMul\"],[[0],[0],[0]]],[3,22,18],[3,23,18],[3,24,18],[2,[\"instHMul\"],[[0]]],[3,26,18],[2,[\"Rat\",\"instMul\"],[]],[3,27,28],[3,25,29],[2,[\"HDiv\",\"hDiv\"],[[0],[0],[0]]],[3,31,18],[3,32,18],[3,33,18],[2,[\"instHDiv\"],[[0]]],[3,35,18],[2,[\"Rat\",\"instDiv\"],[]],[3,36,37],[3,34,38],[2,[\"OfNat\",\"ofNat\"],[[0]]],[3,40,18],[7,16],[3,41,42],[2,[\"Rat\",\"instOfNat\"],[]],[3,44,42],[3,43,45],[3,39,46],[7,25],[3,41,48],[3,44,48],[3,49,50],[3,47,51],[3,30,52],[2,[\"TwinJacobsthal\",\"Stage1\",\"atomicExactDensity\"],[]],[3,54,10],[3,53,55],[3,21,56],[2,[\"TwinJacobsthal\",\"Stage1\",\"AtomicCell\",\"main\"],[]],[2,[\"TwinJacobsthal\",\"Stage1\",\"AtomicGridRow\",\"lower\"],[]],[3,59,8],[3,58,60],[3,57,61],[3,6,62],[7,37],[3,41,64],[3,44,64],[3,65,66],[3,39,67],[7,50],[3,41,69],[3,44,69],[3,70,71],[3,68,72],[3,30,73],[3,74,55],[3,21,75],[3,59,13],[3,58,77],[3,76,78],[3,6,79],[3,17,0],[2,[\"instLENat\"],[]],[3,81,82],[2,[\"TwinJacobsthal\",\"Stage1\",\"AtomicGridRow\",\"loCost\"],[]],[3,84,8],[3,83,85],[2,[\"HPow\",\"hPow\"],[[0],[0],[0]]],[3,87,0],[3,88,0],[3,89,0],[2,[\"instHPow\"],[[0],[0]]],[3,91,0],[3,92,0],[2,[\"Monoid\",\"toNatPow\"],[[0]]],[3,94,0],[2,[\"Nat\",\"instMonoid\"],[]],[3,95,96],[3,93,97],[3,90,98],[3,40,0],[7,10],[3,100,101],[2,[\"instOfNatNat\"],[]],[3,103,101],[3,102,104],[3,99,105],[7,9],[3,100,107],[3,103,107],[3,108,109],[3,106,110],[3,86,111],[3,6,112],[3,84,13],[3,83,114],[3,22,0],[3,116,0],[3,117,0],[3,26,0],[2,[\"instMulNat\"],[]],[3,119,120],[3,118,121],[7,4],[3,100,123],[3,103,123],[3,124,125],[3,122,126],[3,127,111],[3,115,128],[3,113,129],[3,80,130],[3,63,131],[3,16,132],[3,12,133],[4,[\"lower₃\"],4,134,0],[3,5,135],[4,[\"lower₂\"],4,136,0],[3,5,137],[4,[\"q\"],0,138,0]],[[1,[\"TwinJacobsthal\",\"Stage1\",\"NextBandAtomic\"],[],2,139,[[\"TwinJacobsthal\",\"Stage1\",\"NextBandAtomic\"]],[2,26]]]]")

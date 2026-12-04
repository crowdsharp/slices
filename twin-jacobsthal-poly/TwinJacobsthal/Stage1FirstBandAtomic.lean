import Init
import TwinJacobsthal.Stage1AtomicInterval
import TwinJacobsthal.Stage1AtomicSweepRouting
import TwinJacobsthal.Stage1SweepAtomic
import TwinJacobsthal.CheckedProofReplayO102

/- The declarations below were recovered from a Lean 4.19.0 object. Lean rechecks each proof term. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-
TwinJacobsthal.Stage1.FirstBandAtomic
-/
run_cmd Lean.Elab.Command.liftCoreM (TwinJacobsthal.CheckedProofReplay.restore
"[[[2,[\"Nat\"],[]],[1,[0]],[5,[\"q\"],0,1,0],[2,[\"Exists\"],[[1,[0]]]],[2,[\"TwinJacobsthal\",\"Stage1\",\"AtomicGridRow\"],[]],[3,3,4],[2,[\"And\"],[]],[2,[\"TwinJacobsthal\",\"Stage1\",\"AtomicGridRow\",\"Certified\"],[]],[0,1],[3,7,8],[0,2],[3,9,10],[3,6,11],[0,0],[3,7,13],[3,14,10],[3,6,15],[2,[\"LE\",\"le\"],[[0]]],[3,17,0],[2,[\"instLENat\"],[]],[3,18,19],[2,[\"TwinJacobsthal\",\"Stage1\",\"atomScale\"],[]],[3,20,21],[2,[\"HMul\",\"hMul\"],[[0],[0],[0]]],[3,23,0],[3,24,0],[3,25,0],[2,[\"instHMul\"],[[0]]],[3,27,0],[2,[\"instMulNat\"],[]],[3,28,29],[3,26,30],[2,[\"OfNat\",\"ofNat\"],[[0]]],[3,32,0],[7,36],[3,33,34],[2,[\"instOfNatNat\"],[]],[3,36,34],[3,35,37],[3,31,38],[2,[\"TwinJacobsthal\",\"Stage1\",\"AtomicGridRow\",\"lo\"],[]],[3,40,8],[3,39,41],[3,22,42],[3,6,43],[2,[\"TwinJacobsthal\",\"Stage1\",\"AtomicGridRow\",\"loCost\"],[]],[3,45,8],[3,20,46],[7,400000000],[3,33,48],[3,36,48],[3,49,50],[3,47,51],[3,6,52],[7,25],[3,33,54],[3,36,54],[3,55,56],[3,31,57],[2,[\"TwinJacobsthal\",\"Stage1\",\"AtomicGridRow\",\"hi\"],[]],[3,59,13],[3,58,60],[3,20,61],[7,3],[3,33,63],[3,36,63],[3,64,65],[3,31,66],[3,67,21],[3,62,68],[3,6,69],[2,[\"TwinJacobsthal\",\"Stage1\",\"AtomicGridRow\",\"hiCost\"],[]],[3,71,13],[3,20,72],[7,550000],[3,33,74],[3,36,74],[3,75,76],[3,73,77],[3,70,78],[3,53,79],[3,44,80],[3,16,81],[3,12,82],[4,[\"upper\"],4,83,0],[3,5,84],[4,[\"lower\"],4,85,0],[3,5,86],[4,[\"q\"],0,87,0]],[[1,[\"TwinJacobsthal\",\"Stage1\",\"FirstBandAtomic\"],[],2,88,[[\"TwinJacobsthal\",\"Stage1\",\"FirstBandAtomic\"]],[2,26]]]]")

import Init
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.Order.Field.Rat
import TwinJacobsthal.CheckedProofReplayO102

/- The declarations below were recovered from a Lean 4.19.0 object. Lean rechecks each proof term. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-
TwinJacobsthal.Stage1.endpointProductUpper
TwinJacobsthal.Stage1.densityEndpointBudget
-/
run_cmd Lean.Elab.Command.liftCoreM (TwinJacobsthal.CheckedProofReplay.restore
"[[[2,[\"Rat\"],[]],[5,[\"upper\"],0,0,0],[5,[\"lower\"],0,1,0],[5,[\"coefficient\"],0,2,0],[2,[\"ite\"],[[1,[0]]]],[3,4,0],[2,[\"LE\",\"le\"],[[0]]],[3,6,0],[2,[\"Rat\",\"instLE\"],[]],[3,7,8],[2,[\"OfNat\",\"ofNat\"],[[0]]],[3,10,0],[7,0],[3,11,12],[2,[\"Rat\",\"instOfNat\"],[]],[3,14,12],[3,13,15],[3,9,16],[0,2],[3,17,18],[3,5,19],[2,[\"Rat\",\"instDecidableLe\"],[]],[3,21,16],[3,22,18],[3,20,23],[2,[\"HMul\",\"hMul\"],[[0],[0],[0]]],[3,25,0],[3,26,0],[3,27,0],[2,[\"instHMul\"],[[0]]],[3,29,0],[2,[\"Rat\",\"instMul\"],[]],[3,30,31],[3,28,32],[3,33,18],[0,0],[3,34,35],[3,24,36],[0,1],[3,34,38],[3,37,39],[4,[\"upper\"],0,40,0],[4,[\"lower\"],0,41,0],[4,[\"coefficient\"],0,42,0],[2,[\"Nat\"],[]],[5,[\"a\",\"_@\",\"TwinJacobsthal\",\"Stage1RationalEndpointCore\",\"_hyg\",41],44,0,0],[5,[\"n\"],44,2,0],[5,[\"hi\"],45,46,0],[5,[\"lo\"],45,47,0],[5,[\"w\"],45,48,0],[2,[\"HAdd\",\"hAdd\"],[[0],[0],[0]]],[3,50,0],[3,51,0],[3,52,0],[2,[\"instHAdd\"],[[0]]],[3,54,0],[2,[\"Rat\",\"instAdd\"],[]],[3,55,56],[3,53,57],[2,[\"HSub\",\"hSub\"],[[0],[0],[0]]],[3,59,0],[3,60,0],[3,61,0],[2,[\"instHSub\"],[[0]]],[3,63,0],[2,[\"Rat\",\"instSub\"],[]],[3,64,65],[3,62,66],[2,[\"TwinJacobsthal\",\"Stage1\",\"endpointProductUpper\"],[]],[0,5],[3,69,18],[3,58,70],[3,71,38],[3,68,72],[0,4],[3,50,44],[3,75,44],[3,76,44],[3,54,44],[2,[\"instAddNat\"],[]],[3,78,79],[3,77,80],[3,81,18],[3,10,44],[7,1],[3,83,84],[2,[\"instOfNatNat\"],[]],[3,86,84],[3,85,87],[3,82,88],[3,74,89],[3,73,90],[0,3],[3,92,89],[3,91,93],[3,67,94],[3,83,12],[3,86,12],[3,96,97],[3,69,98],[3,33,99],[3,100,35],[3,95,101],[3,58,102],[2,[\"Finset\",\"sum\"],[[0],[0]]],[3,104,44],[3,105,0],[2,[\"Rat\",\"addCommMonoid\"],[]],[3,106,107],[2,[\"Finset\",\"range\"],[]],[3,109,18],[3,108,110],[0,6],[3,112,35],[3,67,113],[3,81,35],[3,115,88],[3,112,116],[3,114,117],[3,68,118],[3,69,116],[3,119,120],[3,74,116],[3,121,122],[4,[\"k\"],44,123,0],[3,111,124],[3,103,125],[4,[\"initial\"],0,126,0],[4,[\"boundary\"],0,127,0],[4,[\"n\"],44,128,0],[4,[\"hi\"],45,129,0],[4,[\"lo\"],45,130,0],[4,[\"w\"],45,131,0]],[[1,[\"TwinJacobsthal\",\"Stage1\",\"endpointProductUpper\"],[],3,43,[[\"TwinJacobsthal\",\"Stage1\",\"endpointProductUpper\"]],[2,16]],[1,[\"TwinJacobsthal\",\"Stage1\",\"densityEndpointBudget\"],[],49,132,[[\"TwinJacobsthal\",\"Stage1\",\"densityEndpointBudget\"]],[2,17]]]]")

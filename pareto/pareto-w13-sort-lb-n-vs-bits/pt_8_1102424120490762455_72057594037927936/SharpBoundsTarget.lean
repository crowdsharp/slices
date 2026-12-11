import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Elements n vs. log₂(n!) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (4 : ℝ) ≤ x ∧ (4 : ℝ) ≤ y ∧ ∃ n ∈ ({4, 8, 16} : Finset ℕ), x ≤ (n : ℝ) ∧ (Real.log ((Nat.factorial n) : ℝ) / Real.log 2) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
private theorem halve_log {u v b r t j : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hb : 0 < b) (h : u^2 ≤ b*v) (hb' : Real.log b = j*Real.log 2)
    (ht : Real.log v ≤ t*Real.log 2) (hr : 2*r = j+t) :
    Real.log u ≤ r*Real.log 2 := by
  have hl := Real.log_le_log (pow_pos hu 2) h
  rw [Real.log_pow,Real.log_mul (ne_of_gt hb) (ne_of_gt hv),hb'] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hmul := congrArg (fun z : ℝ => z * Real.log 2) hr
  change (2*r)*Real.log 2 = (j+t)*Real.log 2 at hmul
  nlinarith only [hl,ht,hmul]

private theorem h56 : Real.log (25882140024916945237534585/19342813113834066795298816:ℝ) ≤ (1:ℝ)*Real.log 2 := by
  rw [one_mul]
  apply Real.log_le_log <;> norm_num
private theorem h55 : Real.log (22374838490770231002502117/19342813113834066795298816:ℝ) ≤ (1/2:ℝ)*Real.log 2 := by
  exact halve_log (v := (25882140024916945237534585/19342813113834066795298816:ℝ)) (b := 1) (j := 0) (t := (1:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h56 (by norm_num)
private theorem h54 : Real.log (14710409908958853746489421/9671406556917033397649408:ℝ) ≤ (3/4:ℝ)*Real.log 2 := by
  exact halve_log (v := (22374838490770231002502117/19342813113834066795298816:ℝ)) (b := 2) (j := 1) (t := (1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h55 (by norm_num)
private theorem h53 : Real.log (33736669052939053714799535/19342813113834066795298816:ℝ) ≤ (7/8:ℝ)*Real.log 2 := by
  exact halve_log (v := (14710409908958853746489421/9671406556917033397649408:ℝ)) (b := 2) (j := 1) (t := (3/4:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h54 (by norm_num)
private theorem h52 : Real.log (12772647381947384039602957/9671406556917033397649408:ℝ) ≤ (7/16:ℝ)*Real.log 2 := by
  exact halve_log (v := (33736669052939053714799535/19342813113834066795298816:ℝ)) (b := 1) (j := 0) (t := (7/8:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h53 (by norm_num)
private theorem h51 : Real.log (7859054193697709521900011/4835703278458516698824704:ℝ) ≤ (23/32:ℝ)*Real.log 2 := by
  exact halve_log (v := (12772647381947384039602957/9671406556917033397649408:ℝ)) (b := 2) (j := 1) (t := (7/16:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h52 (by norm_num)
private theorem h50 : Real.log (24658971310270724579440807/19342813113834066795298816:ℝ) ≤ (23/64:ℝ)*Real.log 2 := by
  exact halve_log (v := (7859054193697709521900011/4835703278458516698824704:ℝ)) (b := 1) (j := 0) (t := (23/32:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h51 (by norm_num)
private theorem h49 : Real.log (3860755567380733701547037/2417851639229258349412352:ℝ) ≤ (87/128:ℝ)*Real.log 2 := by
  exact halve_log (v := (24658971310270724579440807/19342813113834066795298816:ℝ)) (b := 2) (j := 1) (t := (23/64:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h50 (by norm_num)
private theorem h48 : Real.log (17283272076553089885325935/9671406556917033397649408:ℝ) ≤ (215/256:ℝ)*Real.log 2 := by
  exact halve_log (v := (3860755567380733701547037/2417851639229258349412352:ℝ)) (b := 2) (j := 1) (t := (87/128:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h49 (by norm_num)
private theorem h47 : Real.log (25857575360900072226544339/19342813113834066795298816:ℝ) ≤ (215/512:ℝ)*Real.log 2 := by
  exact halve_log (v := (17283272076553089885325935/9671406556917033397649408:ℝ)) (b := 1) (j := 0) (t := (215/256:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h48 (by norm_num)
private theorem h46 : Real.log (5591054505763931523506355/4835703278458516698824704:ℝ) ≤ (215/1024:ℝ)*Real.log 2 := by
  exact halve_log (v := (25857575360900072226544339/19342813113834066795298816:ℝ)) (b := 1) (j := 0) (t := (215/512:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h47 (by norm_num)
private theorem h45 : Real.log (20798723269879006846776769/19342813113834066795298816:ℝ) ≤ (215/2048:ℝ)*Real.log 2 := by
  exact halve_log (v := (5591054505763931523506355/4835703278458516698824704:ℝ)) (b := 1) (j := 0) (t := (215/1024:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h46 (by norm_num)
private theorem h44 : Real.log (20057562594084591713757715/19342813113834066795298816:ℝ) ≤ (215/4096:ℝ)*Real.log 2 := by
  exact halve_log (v := (20798723269879006846776769/19342813113834066795298816:ℝ)) (b := 1) (j := 0) (t := (215/2048:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h45 (by norm_num)
private theorem h43 : Real.log (19696946077410251259107133/19342813113834066795298816:ℝ) ≤ (215/8192:ℝ)*Real.log 2 := by
  exact halve_log (v := (20057562594084591713757715/19342813113834066795298816:ℝ)) (b := 1) (j := 0) (t := (215/4096:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h44 (by norm_num)
private theorem h42 : Real.log (27604142692306656377256287/19342813113834066795298816:ℝ) ≤ (8407/16384:ℝ)*Real.log 2 := by
  exact halve_log (v := (19696946077410251259107133/19342813113834066795298816:ℝ)) (b := 2) (j := 1) (t := (215/8192:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h43 (by norm_num)
private theorem h41 : Real.log (11553590061804339611588431/9671406556917033397649408:ℝ) ≤ (8407/32768:ℝ)*Real.log 2 := by
  exact halve_log (v := (27604142692306656377256287/19342813113834066795298816:ℝ)) (b := 1) (j := 0) (t := (8407/16384:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h42 (by norm_num)
private theorem h40 : Real.log (29898423594519623202400195/19342813113834066795298816:ℝ) ≤ (41175/65536:ℝ)*Real.log 2 := by
  exact halve_log (v := (11553590061804339611588431/9671406556917033397649408:ℝ)) (b := 2) (j := 1) (t := (8407/32768:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h41 (by norm_num)
private theorem h39 : Real.log (6012069215269398643755945/4835703278458516698824704:ℝ) ≤ (41175/131072:ℝ)*Real.log 2 := by
  exact halve_log (v := (29898423594519623202400195/19342813113834066795298816:ℝ)) (b := 1) (j := 0) (t := (41175/65536:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h40 (by norm_num)
private theorem h38 : Real.log (21567598963110475197294985/19342813113834066795298816:ℝ) ≤ (41175/262144:ℝ)*Real.log 2 := by
  exact halve_log (v := (6012069215269398643755945/4835703278458516698824704:ℝ)) (b := 1) (j := 0) (t := (41175/131072:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h39 (by norm_num)
private theorem h37 : Real.log (3610652797874503300166657/2417851639229258349412352:ℝ) ≤ (303319/524288:ℝ)*Real.log 2 := by
  exact halve_log (v := (21567598963110475197294985/19342813113834066795298816:ℝ)) (b := 2) (j := 1) (t := (41175/262144:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h38 (by norm_num)
private theorem h36 : Real.log (16714087745160201422303693/9671406556917033397649408:ℝ) ≤ (827607/1048576:ℝ)*Real.log 2 := by
  exact halve_log (v := (3610652797874503300166657/2417851639229258349412352:ℝ)) (b := 2) (j := 1) (t := (303319/524288:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h37 (by norm_num)
private theorem h35 : Real.log (25428231382573897444049985/19342813113834066795298816:ℝ) ≤ (827607/2097152:ℝ)*Real.log 2 := by
  exact halve_log (v := (16714087745160201422303693/9671406556917033397649408:ℝ)) (b := 1) (j := 0) (t := (827607/1048576:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h36 (by norm_num)
private theorem h34 : Real.log (31364104560738135207625867/19342813113834066795298816:ℝ) ≤ (2924759/4194304:ℝ)*Real.log 2 := by
  exact halve_log (v := (25428231382573897444049985/19342813113834066795298816:ℝ)) (b := 2) (j := 1) (t := (827607/2097152:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h35 (by norm_num)
private theorem h33 : Real.log (6157668049884572906781099/4835703278458516698824704:ℝ) ≤ (2924759/8388608:ℝ)*Real.log 2 := by
  exact halve_log (v := (31364104560738135207625867/19342813113834066795298816:ℝ)) (b := 1) (j := 0) (t := (2924759/4194304:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h34 (by norm_num)
private theorem h32 : Real.log (30868316741402581560308973/19342813113834066795298816:ℝ) ≤ (11313367/16777216:ℝ)*Real.log 2 := by
  exact halve_log (v := (6157668049884572906781099/4835703278458516698824704:ℝ)) (b := 2) (j := 1) (t := (2924759/8388608:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h33 (by norm_num)
private theorem h31 : Real.log (8639155643548053957568657/4835703278458516698824704:ℝ) ≤ (28090583/33554432:ℝ)*Real.log 2 := by
  exact halve_log (v := (30868316741402581560308973/19342813113834066795298816:ℝ)) (b := 2) (j := 1) (t := (11313367/16777216:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h32 (by norm_num)
private theorem h30 : Real.log (12926932082844517087835627/9671406556917033397649408:ℝ) ≤ (28090583/67108864:ℝ)*Real.log 2 := by
  exact halve_log (v := (8639155643548053957568657/4835703278458516698824704:ℝ)) (b := 1) (j := 0) (t := (28090583/33554432:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h31 (by norm_num)
private theorem h29 : Real.log (3953188834770665653337061/2417851639229258349412352:ℝ) ≤ (95199447/134217728:ℝ)*Real.log 2 := by
  exact halve_log (v := (12926932082844517087835627/9671406556917033397649408:ℝ)) (b := 2) (j := 1) (t := (28090583/67108864:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h30 (by norm_num)
private theorem h28 : Real.log (17488944260265048427767987/9671406556917033397649408:ℝ) ≤ (229417175/268435456:ℝ)*Real.log 2 := by
  exact halve_log (v := (3953188834770665653337061/2417851639229258349412352:ℝ)) (b := 2) (j := 1) (t := (95199447/134217728:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h29 (by norm_num)
private theorem h27 : Real.log (26010973852763291387596841/19342813113834066795298816:ℝ) ≤ (229417175/536870912:ℝ)*Real.log 2 := by
  exact halve_log (v := (17488944260265048427767987/9671406556917033397649408:ℝ)) (b := 1) (j := 0) (t := (229417175/268435456:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h28 (by norm_num)
private theorem h26 : Real.log (5607614277384505594014677/4835703278458516698824704:ℝ) ≤ (229417175/1073741824:ℝ)*Real.log 2 := by
  exact halve_log (v := (26010973852763291387596841/19342813113834066795298816:ℝ)) (b := 1) (j := 0) (t := (229417175/536870912:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h27 (by norm_num)
private theorem h25 : Real.log (10414750836285818653475525/9671406556917033397649408:ℝ) ≤ (229417175/2147483648:ℝ)*Real.log 2 := by
  exact halve_log (v := (5607614277384505594014677/4835703278458516698824704:ℝ)) (b := 1) (j := 0) (t := (229417175/1073741824:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h26 (by norm_num)
private theorem h24 : Real.log (28386657362459824999890743/19342813113834066795298816:ℝ) ≤ (2376900823/4294967296:ℝ)*Real.log 2 := by
  exact halve_log (v := (10414750836285818653475525/9671406556917033397649408:ℝ)) (b := 2) (j := 1) (t := (229417175/2147483648:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h25 (by norm_num)
private theorem h23 : Real.log (16569215556092302001057799/9671406556917033397649408:ℝ) ≤ (6671868119/8589934592:ℝ)*Real.log 2 := by
  exact halve_log (v := (28386657362459824999890743/19342813113834066795298816:ℝ)) (b := 2) (j := 1) (t := (2376900823/4294967296:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h24 (by norm_num)
private theorem h22 : Real.log (25317789790750913757137257/19342813113834066795298816:ℝ) ≤ (6671868119/17179869184:ℝ)*Real.log 2 := by
  exact halve_log (v := (16569215556092302001057799/9671406556917033397649408:ℝ)) (b := 1) (j := 0) (t := (6671868119/8589934592:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h23 (by norm_num)
private theorem h21 : Real.log (3911989888382537683276505/2417851639229258349412352:ℝ) ≤ (23851737303/34359738368:ℝ)*Real.log 2 := by
  exact halve_log (v := (25317789790750913757137257/19342813113834066795298816:ℝ)) (b := 2) (j := 1) (t := (6671868119/17179869184:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h22 (by norm_num)
private theorem h20 : Real.log (12301942067347904490353791/9671406556917033397649408:ℝ) ≤ (23851737303/68719476736:ℝ)*Real.log 2 := by
  exact halve_log (v := (3911989888382537683276505/2417851639229258349412352:ℝ)) (b := 1) (j := 0) (t := (23851737303/34359738368:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h21 (by norm_num)
private theorem h19 : Real.log (21815323346030148517018043/19342813113834066795298816:ℝ) ≤ (23851737303/137438953472:ℝ)*Real.log 2 := by
  exact halve_log (v := (12301942067347904490353791/9671406556917033397649408:ℝ)) (b := 1) (j := 0) (t := (23851737303/68719476736:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h20 (by norm_num)
private theorem h18 : Real.log (1815664742465471372970753/1208925819614629174706176:ℝ) ≤ (161290690775/274877906944:ℝ)*Real.log 2 := by
  exact halve_log (v := (21815323346030148517018043/19342813113834066795298816:ℝ)) (b := 2) (j := 1) (t := (23851737303/137438953472:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h19 (by norm_num)
private theorem h17 : Real.log (33523753389326690151515091/19342813113834066795298816:ℝ) ≤ (436168597719/549755813888:ℝ)*Real.log 2 := by
  exact halve_log (v := (1815664742465471372970753/1208925819614629174706176:ℝ)) (b := 2) (j := 1) (t := (161290690775/274877906944:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h18 (by norm_num)
private theorem h16 : Real.log (36012322798842274790971479/19342813113834066795298816:ℝ) ≤ (985924411607/1099511627776:ℝ)*Real.log 2 := by
  exact halve_log (v := (33523753389326690151515091/19342813113834066795298816:ℝ)) (b := 2) (j := 1) (t := (436168597719/549755813888:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h17 (by norm_num)
private theorem h15 : Real.log (13196397516870578652006955/9671406556917033397649408:ℝ) ≤ (985924411607/2199023255552:ℝ)*Real.log 2 := by
  exact halve_log (v := (36012322798842274790971479/19342813113834066795298816:ℝ)) (b := 1) (j := 0) (t := (985924411607/1099511627776:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h16 (by norm_num)
private theorem h14 : Real.log (22594488307757338741335219/19342813113834066795298816:ℝ) ≤ (985924411607/4398046511104:ℝ)*Real.log 2 := by
  exact halve_log (v := (13196397516870578652006955/9671406556917033397649408:ℝ)) (b := 1) (j := 0) (t := (985924411607/2199023255552:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h15 (by norm_num)
private theorem h13 : Real.log (20905524742030732960162607/19342813113834066795298816:ℝ) ≤ (985924411607/8796093022208:ℝ)*Real.log 2 := by
  exact halve_log (v := (22594488307757338741335219/19342813113834066795298816:ℝ)) (b := 1) (j := 0) (t := (985924411607/4398046511104:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h14 (by norm_num)
private theorem h12 : Real.log (7109603172221838287714233/4835703278458516698824704:ℝ) ≤ (9782017433815/17592186044416:ℝ)*Real.log 2 := by
  exact halve_log (v := (20905524742030732960162607/19342813113834066795298816:ℝ)) (b := 2) (j := 1) (t := (985924411607/8796093022208:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h13 (by norm_num)
private theorem h11 : Real.log (33168626799891352138854807/19342813113834066795298816:ℝ) ≤ (27374203478231/35184372088832:ℝ)*Real.log 2 := by
  exact halve_log (v := (7109603172221838287714233/4835703278458516698824704:ℝ)) (b := 2) (j := 1) (t := (9782017433815/17592186044416:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h12 (by norm_num)
private theorem h10 : Real.log (12664660964992376409483585/9671406556917033397649408:ℝ) ≤ (27374203478231/70368744177664:ℝ)*Real.log 2 := by
  exact halve_log (v := (33168626799891352138854807/19342813113834066795298816:ℝ)) (b := 1) (j := 0) (t := (27374203478231/35184372088832:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h11 (by norm_num)
private theorem h9 : Real.log (22134596006971392001855737/19342813113834066795298816:ℝ) ≤ (27374203478231/140737488355328:ℝ)*Real.log 2 := by
  exact halve_log (v := (12664660964992376409483585/9671406556917033397649408:ℝ)) (b := 1) (j := 0) (t := (27374203478231/70368744177664:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h10 (by norm_num)
private theorem h8 : Real.log (14631222674695806368006459/9671406556917033397649408:ℝ) ≤ (168111691833559/281474976710656:ℝ)*Real.log 2 := by
  exact halve_log (v := (22134596006971392001855737/19342813113834066795298816:ℝ)) (b := 2) (j := 1) (t := (27374203478231/140737488355328:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h9 (by norm_num)
private theorem h7 : Real.log (23791133046726984066587565/19342813113834066795298816:ℝ) ≤ (168111691833559/562949953421312:ℝ)*Real.log 2 := by
  exact halve_log (v := (14631222674695806368006459/9671406556917033397649408:ℝ)) (b := 1) (j := 0) (t := (168111691833559/281474976710656:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h8 (by norm_num)
private theorem h6 : Real.log (10725989934374376234781747/9671406556917033397649408:ℝ) ≤ (168111691833559/1125899906842624:ℝ)*Real.log 2 := by
  exact halve_log (v := (23791133046726984066587565/19342813113834066795298816:ℝ)) (b := 1) (j := 0) (t := (168111691833559/562949953421312:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h7 (by norm_num)
private theorem h5 : Real.log (1800480919962205916038895/1208925819614629174706176:ℝ) ≤ (1294011598676183/2251799813685248:ℝ)*Real.log 2 := by
  exact halve_log (v := (10725989934374376234781747/9671406556917033397649408:ℝ)) (b := 2) (j := 1) (t := (168111691833559/1125899906842624:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h6 (by norm_num)
private theorem h4 : Real.log (33383284895218076862104493/19342813113834066795298816:ℝ) ≤ (3545811412361431/4503599627370496:ℝ)*Real.log 2 := by
  exact halve_log (v := (1800480919962205916038895/1208925819614629174706176:ℝ)) (b := 2) (j := 1) (t := (1294011598676183/2251799813685248:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h5 (by norm_num)
private theorem h3 : Real.log (96935851667000390625/73786976294838206464:ℝ) ≤ (3545811412361431/9007199254740992:ℝ)*Real.log 2 := by
  exact halve_log (v := (33383284895218076862104493/19342813113834066795298816:ℝ)) (b := 1) (j := 0) (t := (3545811412361431/4503599627370496:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h4 (by norm_num)
private theorem h2 : Real.log (9845600625/8589934592:ℝ) ≤ (3545811412361431/18014398509481984:ℝ)*Real.log 2 := by
  exact halve_log (v := (96935851667000390625/73786976294838206464:ℝ)) (b := 1) (j := 0) (t := (3545811412361431/9007199254740992:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h3 (by norm_num)
private theorem h1 : Real.log (99225/65536:ℝ) ≤ (21560209921843415/36028797018963968:ℝ)*Real.log 2 := by
  exact halve_log (v := (9845600625/8589934592:ℝ)) (b := 2) (j := 1) (t := (3545811412361431/18014398509481984:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h2 (by norm_num)
private theorem h0 : Real.log (315/256:ℝ) ≤ (21560209921843415/72057594037927936:ℝ)*Real.log 2 := by
  exact halve_log (v := (99225/65536:ℝ)) (b := 1) (j := 0) (t := (21560209921843415/36028797018963968:ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) h1 (by norm_num)
theorem target_point : pareto_pred (8) (1102424120490762455/72057594037927936) := by
  refine ⟨by norm_num,by norm_num,8,by simp,by norm_num,?_⟩
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).2
  have he : ((8:ℕ).factorial:ℝ) = (2:ℝ)^15 * (315/256:ℝ) := by norm_num [Nat.factorial]
  rw [he, Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  calc
    _ ≤ 15*Real.log 2 + (21560209921843415/72057594037927936:ℝ)*Real.log 2 := add_le_add_right h0 _
    _ = _ := by ring
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point

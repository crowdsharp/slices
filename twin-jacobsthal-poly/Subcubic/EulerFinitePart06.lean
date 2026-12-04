import Subcubic.EulerFinitePart04

/-! Generated exact prime-product certificates; see generate_euler_finite.py. -/
set_option maxHeartbeats 2000000
namespace Subcubic.EulerFinite

theorem block_11 :
    eulerFiniteBlock eulerPrimeOneTerm 640 64 ≤ (10000180730/10000000000:ℝ) ∧
      eulerFiniteBlock eulerPrimeSqrtTerm 640 64 ≤ (10006593422/10000000000:ℝ) := by
  have h0 := euler_block_pair_zero 640
  have h1 := euler_block_pair_prime (r:=(35818989/1000000:ℝ))
    (A:=(10000012160/10000000000:ℝ)) (B:=(10000435541/10000000000:ℝ)) h0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := euler_block_pair_composite h1 (by norm_num)
  have h3 := euler_block_pair_composite h2 (by norm_num)
  have h4 := euler_block_pair_prime (r:=(35902646/1000000:ℝ))
    (A:=(10000024207/10000000000:ℝ)) (B:=(10000868062/10000000000:ℝ)) h3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := euler_block_pair_prime (r:=(35930488/1000000:ℝ))
    (A:=(10000036217/10000000000:ℝ)) (B:=(10001299596/10000000000:ℝ)) h4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h6 := euler_block_pair_composite h5 (by norm_num)
  have h7 := euler_block_pair_composite h6 (by norm_num)
  have h8 := euler_block_pair_prime (r:=(36013886/1000000:ℝ))
    (A:=(10000048116/10000000000:ℝ)) (B:=(10001728156/10000000000:ℝ)) h7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h9 := euler_block_pair_composite h8 (by norm_num)
  have h10 := euler_block_pair_prime (r:=(36069377/1000000:ℝ))
    (A:=(10000059942/10000000000:ℝ)) (B:=(10002154759/10000000000:ℝ)) h9
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h11 := euler_block_pair_prime (r:=(36097091/1000000:ℝ))
    (A:=(10000071732/10000000000:ℝ)) (B:=(10002580397/10000000000:ℝ)) h10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h12 := euler_block_pair_composite h11 (by norm_num)
  have h13 := euler_block_pair_prime (r:=(36152454/1000000:ℝ))
    (A:=(10000083449/10000000000:ℝ)) (B:=(10003004100/10000000000:ℝ)) h12
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h14 := euler_block_pair_composite h13 (by norm_num)
  have h15 := euler_block_pair_composite h14 (by norm_num)
  have h16 := euler_block_pair_composite h15 (by norm_num)
  have h17 := euler_block_pair_composite h16 (by norm_num)
  have h18 := euler_block_pair_composite h17 (by norm_num)
  have h19 := euler_block_pair_prime (r:=(36318039/1000000:ℝ))
    (A:=(10000094954/10000000000:ℝ)) (B:=(10003422049/10000000000:ℝ)) h18
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h20 := euler_block_pair_prime (r:=(36345563/1000000:ℝ))
    (A:=(10000106424/10000000000:ℝ)) (B:=(10003839066/10000000000:ℝ)) h19
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h21 := euler_block_pair_composite h20 (by norm_num)
  have h22 := euler_block_pair_composite h21 (by norm_num)
  have h23 := euler_block_pair_prime (r:=(36428011/1000000:ℝ))
    (A:=(10000117791/10000000000:ℝ)) (B:=(10004253274/10000000000:ℝ)) h22
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h24 := euler_block_pair_composite h23 (by norm_num)
  have h25 := euler_block_pair_composite h24 (by norm_num)
  have h26 := euler_block_pair_composite h25 (by norm_num)
  have h27 := euler_block_pair_composite h26 (by norm_num)
  have h28 := euler_block_pair_composite h27 (by norm_num)
  have h29 := euler_block_pair_composite h28 (by norm_num)
  have h30 := euler_block_pair_composite h29 (by norm_num)
  have h31 := euler_block_pair_composite h30 (by norm_num)
  have h32 := euler_block_pair_composite h31 (by norm_num)
  have h33 := euler_block_pair_composite h32 (by norm_num)
  have h34 := euler_block_pair_composite h33 (by norm_num)
  have h35 := euler_block_pair_composite h34 (by norm_num)
  have h36 := euler_block_pair_composite h35 (by norm_num)
  have h37 := euler_block_pair_composite h36 (by norm_num)
  have h38 := euler_block_pair_composite h37 (by norm_num)
  have h39 := euler_block_pair_composite h38 (by norm_num)
  have h40 := euler_block_pair_prime (r:=(36891733/1000000:ℝ))
    (A:=(10000128597/10000000000:ℝ)) (B:=(10004652067/10000000000:ℝ)) h39
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h41 := euler_block_pair_composite h40 (by norm_num)
  have h42 := euler_block_pair_composite h41 (by norm_num)
  have h43 := euler_block_pair_prime (r:=(36972963/1000000:ℝ))
    (A:=(10000139308/10000000000:ℝ)) (B:=(10005048252/10000000000:ℝ)) h42
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h44 := euler_block_pair_composite h43 (by norm_num)
  have h45 := euler_block_pair_composite h44 (by norm_num)
  have h46 := euler_block_pair_prime (r:=(37054014/1000000:ℝ))
    (A:=(10000149926/10000000000:ℝ)) (B:=(10005441857/10000000000:ℝ)) h45
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h47 := euler_block_pair_composite h46 (by norm_num)
  have h48 := euler_block_pair_composite h47 (by norm_num)
  have h49 := euler_block_pair_composite h48 (by norm_num)
  have h50 := euler_block_pair_prime (r:=(37161808/1000000:ℝ))
    (A:=(10000160421/10000000000:ℝ)) (B:=(10005832060/10000000000:ℝ)) h49
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h51 := euler_block_pair_composite h50 (by norm_num)
  have h52 := euler_block_pair_composite h51 (by norm_num)
  have h53 := euler_block_pair_composite h52 (by norm_num)
  have h54 := euler_block_pair_composite h53 (by norm_num)
  have h55 := euler_block_pair_composite h54 (by norm_num)
  have h56 := euler_block_pair_composite h55 (by norm_num)
  have h57 := euler_block_pair_composite h56 (by norm_num)
  have h58 := euler_block_pair_composite h57 (by norm_num)
  have h59 := euler_block_pair_prime (r:=(37403208/1000000:ℝ))
    (A:=(10000170648/10000000000:ℝ)) (B:=(10006214768/10000000000:ℝ)) h58
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h60 := euler_block_pair_composite h59 (by norm_num)
  have h61 := euler_block_pair_composite h60 (by norm_num)
  have h62 := euler_block_pair_composite h61 (by norm_num)
  have h63 := euler_block_pair_composite h62 (by norm_num)
  have h64 := euler_block_pair_prime (r:=(37536648/1000000:ℝ))
    (A:=(10000180730/10000000000:ℝ)) (B:=(10006593422/10000000000:ℝ)) h63
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact h64

theorem block_12 :
    eulerFiniteBlock eulerPrimeOneTerm 704 64 ≤ (10000176251/10000000000:ℝ) ∧
      eulerFiniteBlock eulerPrimeSqrtTerm 704 64 ≤ (10006755522/10000000000:ℝ) := by
  have h0 := euler_block_pair_zero 704
  have h1 := euler_block_pair_composite h0 (by norm_num)
  have h2 := euler_block_pair_composite h1 (by norm_num)
  have h3 := euler_block_pair_composite h2 (by norm_num)
  have h4 := euler_block_pair_composite h3 (by norm_num)
  have h5 := euler_block_pair_composite h4 (by norm_num)
  have h6 := euler_block_pair_composite h5 (by norm_num)
  have h7 := euler_block_pair_prime (r:=(37722672/1000000:ℝ))
    (A:=(10000009884/10000000000:ℝ)) (B:=(10000372845/10000000000:ℝ)) h6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h8 := euler_block_pair_composite h7 (by norm_num)
  have h9 := euler_block_pair_prime (r:=(37775653/1000000:ℝ))
    (A:=(10000019713/10000000000:ℝ)) (B:=(10000744137/10000000000:ℝ)) h8
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h10 := euler_block_pair_prime (r:=(37802116/1000000:ℝ))
    (A:=(10000029515/10000000000:ℝ)) (B:=(10001114663/10000000000:ℝ)) h9
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h11 := euler_block_pair_composite h10 (by norm_num)
  have h12 := euler_block_pair_prime (r:=(37854986/1000000:ℝ))
    (A:=(10000039262/10000000000:ℝ)) (B:=(10001483652/10000000000:ℝ)) h11
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h13 := euler_block_pair_composite h12 (by norm_num)
  have h14 := euler_block_pair_composite h13 (by norm_num)
  have h15 := euler_block_pair_prime (r:=(37934153/1000000:ℝ))
    (A:=(10000048928/10000000000:ℝ)) (B:=(10001850348/10000000000:ℝ)) h14
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h16 := euler_block_pair_composite h15 (by norm_num)
  have h17 := euler_block_pair_composite h16 (by norm_num)
  have h18 := euler_block_pair_composite h17 (by norm_num)
  have h19 := euler_block_pair_prime (r:=(38039453/1000000:ℝ))
    (A:=(10000058487/10000000000:ℝ)) (B:=(10002214019/10000000000:ℝ)) h18
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h20 := euler_block_pair_composite h19 (by norm_num)
  have h21 := euler_block_pair_prime (r:=(38091993/1000000:ℝ))
    (A:=(10000067993/10000000000:ℝ)) (B:=(10002576199/10000000000:ℝ)) h20
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h22 := euler_block_pair_prime (r:=(38118237/1000000:ℝ))
    (A:=(10000077473/10000000000:ℝ)) (B:=(10002937645/10000000000:ℝ)) h21
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h23 := euler_block_pair_composite h22 (by norm_num)
  have h24 := euler_block_pair_composite h23 (by norm_num)
  have h25 := euler_block_pair_prime (r:=(38196858/1000000:ℝ))
    (A:=(10000086876/10000000000:ℝ)) (B:=(10003296875/10000000000:ℝ)) h24
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h26 := euler_block_pair_composite h25 (by norm_num)
  have h27 := euler_block_pair_composite h26 (by norm_num)
  have h28 := euler_block_pair_composite h27 (by norm_num)
  have h29 := euler_block_pair_composite h28 (by norm_num)
  have h30 := euler_block_pair_composite h29 (by norm_num)
  have h31 := euler_block_pair_prime (r:=(38353617/1000000:ℝ))
    (A:=(10000096126/10000000000:ℝ)) (B:=(10003651729/10000000000:ℝ)) h30
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h32 := euler_block_pair_composite h31 (by norm_num)
  have h33 := euler_block_pair_composite h32 (by norm_num)
  have h34 := euler_block_pair_composite h33 (by norm_num)
  have h35 := euler_block_pair_composite h34 (by norm_num)
  have h36 := euler_block_pair_prime (r:=(38483762/1000000:ℝ))
    (A:=(10000105251/10000000000:ℝ)) (B:=(10004003006/10000000000:ℝ)) h35
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h37 := euler_block_pair_prime (r:=(38509739/1000000:ℝ))
    (A:=(10000114352/10000000000:ℝ)) (B:=(10004353585/10000000000:ℝ)) h36
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h38 := euler_block_pair_composite h37 (by norm_num)
  have h39 := euler_block_pair_prime (r:=(38561638/1000000:ℝ))
    (A:=(10000123404/10000000000:ℝ)) (B:=(10004702762/10000000000:ℝ)) h38
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h40 := euler_block_pair_prime (r:=(38587562/1000000:ℝ))
    (A:=(10000132431/10000000000:ℝ)) (B:=(10005051247/10000000000:ℝ)) h39
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h41 := euler_block_pair_composite h40 (by norm_num)
  have h42 := euler_block_pair_prime (r:=(38639358/1000000:ℝ))
    (A:=(10000141410/10000000000:ℝ)) (B:=(10005398344/10000000000:ℝ)) h41
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h43 := euler_block_pair_composite h42 (by norm_num)
  have h44 := euler_block_pair_composite h43 (by norm_num)
  have h45 := euler_block_pair_prime (r:=(38716921/1000000:ℝ))
    (A:=(10000150317/10000000000:ℝ)) (B:=(10005743370/10000000000:ℝ)) h44
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h46 := euler_block_pair_composite h45 (by norm_num)
  have h47 := euler_block_pair_composite h46 (by norm_num)
  have h48 := euler_block_pair_composite h47 (by norm_num)
  have h49 := euler_block_pair_composite h48 (by norm_num)
  have h50 := euler_block_pair_composite h49 (by norm_num)
  have h51 := euler_block_pair_prime (r:=(38871583/1000000:ℝ))
    (A:=(10000159083/10000000000:ℝ)) (B:=(10006084304/10000000000:ℝ)) h50
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h52 := euler_block_pair_composite h51 (by norm_num)
  have h53 := euler_block_pair_composite h52 (by norm_num)
  have h54 := euler_block_pair_composite h53 (by norm_num)
  have h55 := euler_block_pair_composite h54 (by norm_num)
  have h56 := euler_block_pair_composite h55 (by norm_num)
  have h57 := euler_block_pair_prime (r:=(39025632/1000000:ℝ))
    (A:=(10000167712/10000000000:ℝ)) (B:=(10006421227/10000000000:ℝ)) h56
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h58 := euler_block_pair_composite h57 (by norm_num)
  have h59 := euler_block_pair_composite h58 (by norm_num)
  have h60 := euler_block_pair_composite h59 (by norm_num)
  have h61 := euler_block_pair_prime (r:=(39127995/1000000:ℝ))
    (A:=(10000176251/10000000000:ℝ)) (B:=(10006755522/10000000000:ℝ)) h60
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h62 := euler_block_pair_composite h61 (by norm_num)
  have h63 := euler_block_pair_composite h62 (by norm_num)
  have h64 := euler_block_pair_composite h63 (by norm_num)
  exact h64

end Subcubic.EulerFinite

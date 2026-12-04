import Subcubic.EulerFinitePart01

/-! Generated exact prime-product certificates; see generate_euler_finite.py. -/
set_option maxHeartbeats 2000000
namespace Subcubic.EulerFinite

theorem block_5 :
    eulerFiniteBlock eulerPrimeOneTerm 256 64 ≤ (10001131937/10000000000:ℝ) ∧
      eulerFiniteBlock eulerPrimeSqrtTerm 256 64 ≤ (10027255689/10000000000:ℝ) := by
  have h0 := euler_block_pair_zero 256
  have h1 := euler_block_pair_composite h0 (by norm_num)
  have h2 := euler_block_pair_composite h1 (by norm_num)
  have h3 := euler_block_pair_composite h2 (by norm_num)
  have h4 := euler_block_pair_prime (r:=(22825424/1000000:ℝ))
    (A:=(10000073823/10000000000:ℝ)) (B:=(10001685031/10000000000:ℝ)) h3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := euler_block_pair_prime (r:=(22869193/1000000:ℝ))
    (A:=(10000147083/10000000000:ℝ)) (B:=(10003360676/10000000000:ℝ)) h4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h6 := euler_block_pair_composite h5 (by norm_num)
  have h7 := euler_block_pair_composite h6 (by norm_num)
  have h8 := euler_block_pair_composite h7 (by norm_num)
  have h9 := euler_block_pair_composite h8 (by norm_num)
  have h10 := euler_block_pair_composite h9 (by norm_num)
  have h11 := euler_block_pair_composite h10 (by norm_num)
  have h12 := euler_block_pair_composite h11 (by norm_num)
  have h13 := euler_block_pair_composite h12 (by norm_num)
  have h14 := euler_block_pair_prime (r:=(23259406/1000000:ℝ))
    (A:=(10000215545/10000000000:ℝ)) (B:=(10004953558/10000000000:ℝ)) h13
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h15 := euler_block_pair_composite h14 (by norm_num)
  have h16 := euler_block_pair_composite h15 (by norm_num)
  have h17 := euler_block_pair_prime (r:=(23388031/1000000:ℝ))
    (A:=(10000282512/10000000000:ℝ)) (B:=(10006520522/10000000000:ℝ)) h16
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h18 := euler_block_pair_composite h17 (by norm_num)
  have h19 := euler_block_pair_composite h18 (by norm_num)
  have h20 := euler_block_pair_composite h19 (by norm_num)
  have h21 := euler_block_pair_composite h20 (by norm_num)
  have h22 := euler_block_pair_prime (r:=(23600847/1000000:ℝ))
    (A:=(10000347095/10000000000:ℝ)) (B:=(10008045666/10000000000:ℝ)) h21
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h23 := euler_block_pair_composite h22 (by norm_num)
  have h24 := euler_block_pair_composite h23 (by norm_num)
  have h25 := euler_block_pair_prime (r:=(23727621/1000000:ℝ))
    (A:=(10000410308/10000000000:ℝ)) (B:=(10009546694/10000000000:ℝ)) h24
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h26 := euler_block_pair_composite h25 (by norm_num)
  have h27 := euler_block_pair_composite h26 (by norm_num)
  have h28 := euler_block_pair_prime (r:=(23853720/1000000:ℝ))
    (A:=(10000472194/10000000000:ℝ)) (B:=(10011024237/10000000000:ℝ)) h27
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h29 := euler_block_pair_prime (r:=(23895606/1000000:ℝ))
    (A:=(10000533647/10000000000:ℝ)) (B:=(10012494232/10000000000:ℝ)) h28
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h30 := euler_block_pair_composite h29 (by norm_num)
  have h31 := euler_block_pair_composite h30 (by norm_num)
  have h32 := euler_block_pair_prime (r:=(24020824/1000000:ℝ))
    (A:=(10000593828/10000000000:ℝ)) (B:=(10013941544/10000000000:ℝ)) h31
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h33 := euler_block_pair_composite h32 (by norm_num)
  have h34 := euler_block_pair_composite h33 (by norm_num)
  have h35 := euler_block_pair_composite h34 (by norm_num)
  have h36 := euler_block_pair_composite h35 (by norm_num)
  have h37 := euler_block_pair_prime (r:=(24228082/1000000:ℝ))
    (A:=(10000651975/10000000000:ℝ)) (B:=(10015352192/10000000000:ℝ)) h36
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h38 := euler_block_pair_composite h37 (by norm_num)
  have h39 := euler_block_pair_composite h38 (by norm_num)
  have h40 := euler_block_pair_prime (r:=(24351591/1000000:ℝ))
    (A:=(10000708950/10000000000:ℝ)) (B:=(10016741656/10000000000:ℝ)) h39
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h41 := euler_block_pair_composite h40 (by norm_num)
  have h42 := euler_block_pair_composite h41 (by norm_num)
  have h43 := euler_block_pair_prime (r:=(24474476/1000000:ℝ))
    (A:=(10000764789/10000000000:ℝ)) (B:=(10018110462/10000000000:ℝ)) h42
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h44 := euler_block_pair_prime (r:=(24515301/1000000:ℝ))
    (A:=(10000820257/10000000000:ℝ)) (B:=(10019472620/10000000000:ℝ)) h43
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h45 := euler_block_pair_composite h44 (by norm_num)
  have h46 := euler_block_pair_composite h45 (by norm_num)
  have h47 := euler_block_pair_prime (r:=(24637369/1000000:ℝ))
    (A:=(10000874633/10000000000:ℝ)) (B:=(10020814792/10000000000:ℝ)) h46
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h48 := euler_block_pair_composite h47 (by norm_num)
  have h49 := euler_block_pair_composite h48 (by norm_num)
  have h50 := euler_block_pair_prime (r:=(24758836/1000000:ℝ))
    (A:=(10000927949/10000000000:ℝ)) (B:=(10022137462/10000000000:ℝ)) h49
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h51 := euler_block_pair_composite h50 (by norm_num)
  have h52 := euler_block_pair_prime (r:=(24839484/1000000:ℝ))
    (A:=(10000980576/10000000000:ℝ)) (B:=(10023447450/10000000000:ℝ)) h51
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h53 := euler_block_pair_prime (r:=(24879710/1000000:ℝ))
    (A:=(10001032863/10000000000:ℝ)) (B:=(10024751258/10000000000:ℝ)) h52
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h54 := euler_block_pair_composite h53 (by norm_num)
  have h55 := euler_block_pair_composite h54 (by norm_num)
  have h56 := euler_block_pair_composite h55 (by norm_num)
  have h57 := euler_block_pair_composite h56 (by norm_num)
  have h58 := euler_block_pair_composite h57 (by norm_num)
  have h59 := euler_block_pair_prime (r:=(25119713/1000000:ℝ))
    (A:=(10001083179/10000000000:ℝ)) (B:=(10026018176/10000000000:ℝ)) h58
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h60 := euler_block_pair_composite h59 (by norm_num)
  have h61 := euler_block_pair_composite h60 (by norm_num)
  have h62 := euler_block_pair_composite h61 (by norm_num)
  have h63 := euler_block_pair_composite h62 (by norm_num)
  have h64 := euler_block_pair_prime (r:=(25317977/1000000:ℝ))
    (A:=(10001131937/10000000000:ℝ)) (B:=(10027255689/10000000000:ℝ)) h63
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact h64

theorem block_6 :
    eulerFiniteBlock eulerPrimeOneTerm 320 64 ≤ (10000814448/10000000000:ℝ) ∧
      eulerFiniteBlock eulerPrimeSqrtTerm 320 64 ≤ (10021563030/10000000000:ℝ) := by
  have h0 := euler_block_pair_zero 320
  have h1 := euler_block_pair_prime (r:=(25357444/1000000:ℝ))
    (A:=(10000048449/10000000000:ℝ)) (B:=(10001228541/10000000000:ℝ)) h0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := euler_block_pair_composite h1 (by norm_num)
  have h3 := euler_block_pair_prime (r:=(25436194/1000000:ℝ))
    (A:=(10000096301/10000000000:ℝ)) (B:=(10002445845/10000000000:ℝ)) h2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := euler_block_pair_composite h3 (by norm_num)
  have h5 := euler_block_pair_composite h4 (by norm_num)
  have h6 := euler_block_pair_prime (r:=(25553864/1000000:ℝ))
    (A:=(10000143277/10000000000:ℝ)) (B:=(10003646539/10000000000:ℝ)) h5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h7 := euler_block_pair_composite h6 (by norm_num)
  have h8 := euler_block_pair_composite h7 (by norm_num)
  have h9 := euler_block_pair_prime (r:=(25670995/1000000:ℝ))
    (A:=(10000189401/10000000000:ℝ)) (B:=(10004830998/10000000000:ℝ)) h8
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h10 := euler_block_pair_prime (r:=(25709920/1000000:ℝ))
    (A:=(10000235247/10000000000:ℝ)) (B:=(10006010219/10000000000:ℝ)) h9
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h11 := euler_block_pair_composite h10 (by norm_num)
  have h12 := euler_block_pair_composite h11 (by norm_num)
  have h13 := euler_block_pair_composite h12 (by norm_num)
  have h14 := euler_block_pair_composite h13 (by norm_num)
  have h15 := euler_block_pair_composite h14 (by norm_num)
  have h16 := euler_block_pair_prime (r:=(25942243/1000000:ℝ))
    (A:=(10000279471/10000000000:ℝ)) (B:=(10007158146/10000000000:ℝ)) h15
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h17 := euler_block_pair_composite h16 (by norm_num)
  have h18 := euler_block_pair_prime (r:=(26019223/1000000:ℝ))
    (A:=(10000323174/10000000000:ℝ)) (B:=(10008296035/10000000000:ℝ)) h17
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h19 := euler_block_pair_composite h18 (by norm_num)
  have h20 := euler_block_pair_composite h19 (by norm_num)
  have h21 := euler_block_pair_prime (r:=(26134268/1000000:ℝ))
    (A:=(10000366112/10000000000:ℝ)) (B:=(10009419076/10000000000:ℝ)) h20
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h22 := euler_block_pair_composite h21 (by norm_num)
  have h23 := euler_block_pair_composite h22 (by norm_num)
  have h24 := euler_block_pair_composite h23 (by norm_num)
  have h25 := euler_block_pair_prime (r:=(26286878/1000000:ℝ))
    (A:=(10000408061/10000000000:ℝ)) (B:=(10010522776/10000000000:ℝ)) h24
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h26 := euler_block_pair_composite h25 (by norm_num)
  have h27 := euler_block_pair_composite h26 (by norm_num)
  have h28 := euler_block_pair_composite h27 (by norm_num)
  have h29 := euler_block_pair_composite h28 (by norm_num)
  have h30 := euler_block_pair_prime (r:=(26476404/1000000:ℝ))
    (A:=(10000448821/10000000000:ℝ)) (B:=(10011603040/10000000000:ℝ)) h29
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h31 := euler_block_pair_composite h30 (by norm_num)
  have h32 := euler_block_pair_composite h31 (by norm_num)
  have h33 := euler_block_pair_composite h32 (by norm_num)
  have h34 := euler_block_pair_prime (r:=(26627053/1000000:ℝ))
    (A:=(10000488666/10000000000:ℝ)) (B:=(10012665169/10000000000:ℝ)) h33
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h35 := euler_block_pair_composite h34 (by norm_num)
  have h36 := euler_block_pair_composite h35 (by norm_num)
  have h37 := euler_block_pair_composite h36 (by norm_num)
  have h38 := euler_block_pair_composite h37 (by norm_num)
  have h39 := euler_block_pair_prime (r:=(26814175/1000000:ℝ))
    (A:=(10000527410/10000000000:ℝ)) (B:=(10013705307/10000000000:ℝ)) h38
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h40 := euler_block_pair_composite h39 (by norm_num)
  have h41 := euler_block_pair_composite h40 (by norm_num)
  have h42 := euler_block_pair_composite h41 (by norm_num)
  have h43 := euler_block_pair_prime (r:=(26962937/1000000:ℝ))
    (A:=(10000565305/10000000000:ℝ)) (B:=(10014728414/10000000000:ℝ)) h42
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h44 := euler_block_pair_composite h43 (by norm_num)
  have h45 := euler_block_pair_composite h44 (by norm_num)
  have h46 := euler_block_pair_prime (r:=(27073972/1000000:ℝ))
    (A:=(10000602582/10000000000:ℝ)) (B:=(10015739077/10000000000:ℝ)) h45
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h47 := euler_block_pair_composite h46 (by norm_num)
  have h48 := euler_block_pair_composite h47 (by norm_num)
  have h49 := euler_block_pair_prime (r:=(27184554/1000000:ℝ))
    (A:=(10000639256/10000000000:ℝ)) (B:=(10016737546/10000000000:ℝ)) h48
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h50 := euler_block_pair_composite h49 (by norm_num)
  have h51 := euler_block_pair_prime (r:=(27258026/1000000:ℝ))
    (A:=(10000675536/10000000000:ℝ)) (B:=(10017728054/10000000000:ℝ)) h50
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h52 := euler_block_pair_composite h51 (by norm_num)
  have h53 := euler_block_pair_composite h52 (by norm_num)
  have h54 := euler_block_pair_composite h53 (by norm_num)
  have h55 := euler_block_pair_prime (r:=(27404379/1000000:ℝ))
    (A:=(10000711047/10000000000:ℝ)) (B:=(10018702860/10000000000:ℝ)) h54
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h56 := euler_block_pair_composite h55 (by norm_num)
  have h57 := euler_block_pair_composite h56 (by norm_num)
  have h58 := euler_block_pair_prime (r:=(27513632/1000000:ℝ))
    (A:=(10000745997/10000000000:ℝ)) (B:=(10019666183/10000000000:ℝ)) h57
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h59 := euler_block_pair_composite h58 (by norm_num)
  have h60 := euler_block_pair_prime (r:=(27586228/1000000:ℝ))
    (A:=(10000780581/10000000000:ℝ)) (B:=(10020622006/10000000000:ℝ)) h59
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h61 := euler_block_pair_composite h60 (by norm_num)
  have h62 := euler_block_pair_composite h61 (by norm_num)
  have h63 := euler_block_pair_composite h62 (by norm_num)
  have h64 := euler_block_pair_prime (r:=(27730849/1000000:ℝ))
    (A:=(10000814448/10000000000:ℝ)) (B:=(10021563030/10000000000:ℝ)) h63
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact h64

end Subcubic.EulerFinite

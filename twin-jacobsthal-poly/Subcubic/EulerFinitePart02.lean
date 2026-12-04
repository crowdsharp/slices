import Subcubic.EulerFiniteCertificates

/-! Generated exact prime-product certificates; see generate_euler_finite.py. -/
set_option maxHeartbeats 2000000
namespace Subcubic.EulerFinite

theorem block_3 :
    eulerFiniteBlock eulerPrimeOneTerm 128 64 ≤ (10004243740/10000000000:ℝ) ∧
      eulerFiniteBlock eulerPrimeSqrtTerm 128 64 ≤ (10075178214/10000000000:ℝ) := by
  have h0 := euler_block_pair_zero 128
  have h1 := euler_block_pair_composite h0 (by norm_num)
  have h2 := euler_block_pair_composite h1 (by norm_num)
  have h3 := euler_block_pair_prime (r:=(16217274/1000000:ℝ))
    (A:=(10000290251/10000000000:ℝ)) (B:=(10004707073/10000000000:ℝ)) h2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := euler_block_pair_composite h3 (by norm_num)
  have h5 := euler_block_pair_composite h4 (by norm_num)
  have h6 := euler_block_pair_prime (r:=(16401219/1000000:ℝ))
    (A:=(10000567683/10000000000:ℝ)) (B:=(10009259296/10000000000:ℝ)) h5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h7 := euler_block_pair_prime (r:=(16462077/1000000:ℝ))
    (A:=(10000841035/10000000000:ℝ)) (B:=(10013763143/10000000000:ℝ)) h6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h8 := euler_block_pair_composite h7 (by norm_num)
  have h9 := euler_block_pair_composite h8 (by norm_num)
  have h10 := euler_block_pair_prime (r:=(16643316/1000000:ℝ))
    (A:=(10001102660/10000000000:ℝ)) (B:=(10018123062/10000000000:ℝ)) h9
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h11 := euler_block_pair_composite h10 (by norm_num)
  have h12 := euler_block_pair_prime (r:=(16763054/1000000:ℝ))
    (A:=(10001356883/10000000000:ℝ)) (B:=(10022391856/10000000000:ℝ)) h11
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h13 := euler_block_pair_prime (r:=(16822603/1000000:ℝ))
    (A:=(10001607525/10000000000:ℝ)) (B:=(10026617171/10000000000:ℝ)) h12
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h14 := euler_block_pair_composite h13 (by norm_num)
  have h15 := euler_block_pair_composite h14 (by norm_num)
  have h16 := euler_block_pair_composite h15 (by norm_num)
  have h17 := euler_block_pair_composite h16 (by norm_num)
  have h18 := euler_block_pair_prime (r:=(17117242/1000000:ℝ))
    (A:=(10001841328/10000000000:ℝ)) (B:=(10030629235/10000000000:ℝ)) h17
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h19 := euler_block_pair_composite h18 (by norm_num)
  have h20 := euler_block_pair_composite h19 (by norm_num)
  have h21 := euler_block_pair_composite h20 (by norm_num)
  have h22 := euler_block_pair_composite h21 (by norm_num)
  have h23 := euler_block_pair_composite h22 (by norm_num)
  have h24 := euler_block_pair_composite h23 (by norm_num)
  have h25 := euler_block_pair_prime (r:=(17521415/1000000:ℝ))
    (A:=(10002054265/10000000000:ℝ)) (B:=(10034370923/10000000000:ℝ)) h24
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h26 := euler_block_pair_composite h25 (by norm_num)
  have h27 := euler_block_pair_prime (r:=(17635192/1000000:ℝ))
    (A:=(10002261755/10000000000:ℝ)) (B:=(10038041872/10000000000:ℝ)) h26
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h28 := euler_block_pair_prime (r:=(17691806/1000000:ℝ))
    (A:=(10002466602/10000000000:ℝ)) (B:=(10041678947/10000000000:ℝ)) h27
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h29 := euler_block_pair_composite h28 (by norm_num)
  have h30 := euler_block_pair_prime (r:=(17804493/1000000:ℝ))
    (A:=(10002666308/10000000000:ℝ)) (B:=(10045248548/10000000000:ℝ)) h29
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h31 := euler_block_pair_composite h30 (by norm_num)
  have h32 := euler_block_pair_composite h31 (by norm_num)
  have h33 := euler_block_pair_composite h32 (by norm_num)
  have h34 := euler_block_pair_composite h33 (by norm_num)
  have h35 := euler_block_pair_composite h34 (by norm_num)
  have h36 := euler_block_pair_composite h35 (by norm_num)
  have h37 := euler_block_pair_prime (r:=(18193405/1000000:ℝ))
    (A:=(10002849457/10000000000:ℝ)) (B:=(10048594832/10000000000:ℝ)) h36
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h38 := euler_block_pair_composite h37 (by norm_num)
  have h39 := euler_block_pair_composite h38 (by norm_num)
  have h40 := euler_block_pair_prime (r:=(18357559/1000000:ℝ))
    (A:=(10003026136/10000000000:ℝ)) (B:=(10051853058/10000000000:ℝ)) h39
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h41 := euler_block_pair_composite h40 (by norm_num)
  have h42 := euler_block_pair_composite h41 (by norm_num)
  have h43 := euler_block_pair_composite h42 (by norm_num)
  have h44 := euler_block_pair_composite h43 (by norm_num)
  have h45 := euler_block_pair_prime (r:=(18627936/1000000:ℝ))
    (A:=(10003192768/10000000000:ℝ)) (B:=(10054972202/10000000000:ℝ)) h44
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h46 := euler_block_pair_prime (r:=(18681541/1000000:ℝ))
    (A:=(10003357495/10000000000:ℝ)) (B:=(10058065480/10000000000:ℝ)) h45
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h47 := euler_block_pair_composite h46 (by norm_num)
  have h48 := euler_block_pair_prime (r:=(18788294/1000000:ℝ))
    (A:=(10003518508/10000000000:ℝ)) (B:=(10061107167/10000000000:ℝ)) h47
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h49 := euler_block_pair_composite h48 (by norm_num)
  have h50 := euler_block_pair_composite h49 (by norm_num)
  have h51 := euler_block_pair_prime (r:=(18947295/1000000:ℝ))
    (A:=(10003674179/10000000000:ℝ)) (B:=(10064073676/10000000000:ℝ)) h50
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h52 := euler_block_pair_composite h51 (by norm_num)
  have h53 := euler_block_pair_composite h52 (by norm_num)
  have h54 := euler_block_pair_composite h53 (by norm_num)
  have h55 := euler_block_pair_prime (r:=(19157244/1000000:ℝ))
    (A:=(10003823130/10000000000:ℝ)) (B:=(10066944389/10000000000:ℝ)) h54
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h56 := euler_block_pair_composite h55 (by norm_num)
  have h57 := euler_block_pair_composite h56 (by norm_num)
  have h58 := euler_block_pair_prime (r:=(19313207/1000000:ℝ))
    (A:=(10003967324/10000000000:ℝ)) (B:=(10069746791/10000000000:ℝ)) h57
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h59 := euler_block_pair_composite h58 (by norm_num)
  have h60 := euler_block_pair_composite h59 (by norm_num)
  have h61 := euler_block_pair_prime (r:=(19467922/1000000:ℝ))
    (A:=(10004106984/10000000000:ℝ)) (B:=(10072483554/10000000000:ℝ)) h60
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h62 := euler_block_pair_composite h61 (by norm_num)
  have h63 := euler_block_pair_prime (r:=(19570385/1000000:ℝ))
    (A:=(10004243740/10000000000:ℝ)) (B:=(10075178214/10000000000:ℝ)) h62
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h64 := euler_block_pair_composite h63 (by norm_num)
  exact h64

theorem block_4 :
    eulerFiniteBlock eulerPrimeOneTerm 192 64 ≤ (10002119915/10000000000:ℝ) ∧
      eulerFiniteBlock eulerPrimeSqrtTerm 192 64 ≤ (10044735917/10000000000:ℝ) := by
  have h0 := euler_block_pair_zero 192
  have h1 := euler_block_pair_composite h0 (by norm_num)
  have h2 := euler_block_pair_prime (r:=(19723082/1000000:ℝ))
    (A:=(10000132511/10000000000:ℝ)) (B:=(10002613506/10000000000:ℝ)) h1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := euler_block_pair_composite h2 (by norm_num)
  have h4 := euler_block_pair_composite h3 (by norm_num)
  have h5 := euler_block_pair_composite h4 (by norm_num)
  have h6 := euler_block_pair_prime (r:=(19924858/1000000:ℝ))
    (A:=(10000259730/10000000000:ℝ)) (B:=(10005148945/10000000000:ℝ)) h5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h7 := euler_block_pair_composite h6 (by norm_num)
  have h8 := euler_block_pair_prime (r:=(20024984/1000000:ℝ))
    (A:=(10000384422/10000000000:ℝ)) (B:=(10007647112/10000000000:ℝ)) h7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h9 := euler_block_pair_composite h8 (by norm_num)
  have h10 := euler_block_pair_composite h9 (by norm_num)
  have h11 := euler_block_pair_composite h10 (by norm_num)
  have h12 := euler_block_pair_prime (r:=(20223748/1000000:ℝ))
    (A:=(10000504279/10000000000:ℝ)) (B:=(10010072830/10000000000:ℝ)) h11
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h13 := euler_block_pair_composite h12 (by norm_num)
  have h14 := euler_block_pair_composite h13 (by norm_num)
  have h15 := euler_block_pair_composite h14 (by norm_num)
  have h16 := euler_block_pair_composite h15 (by norm_num)
  have h17 := euler_block_pair_prime (r:=(20469489/1000000:ℝ))
    (A:=(10000618478/10000000000:ℝ)) (B:=(10012412659/10000000000:ℝ)) h16
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h18 := euler_block_pair_prime (r:=(20518284/1000000:ℝ))
    (A:=(10000731595/10000000000:ℝ)) (B:=(10014736351/10000000000:ℝ)) h17
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h19 := euler_block_pair_composite h18 (by norm_num)
  have h20 := euler_block_pair_composite h19 (by norm_num)
  have h21 := euler_block_pair_composite h20 (by norm_num)
  have h22 := euler_block_pair_composite h21 (by norm_num)
  have h23 := euler_block_pair_prime (r:=(20760539/1000000:ℝ))
    (A:=(10000839519/10000000000:ℝ)) (B:=(10016980039/10000000000:ℝ)) h22
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h24 := euler_block_pair_prime (r:=(20808652/1000000:ℝ))
    (A:=(10000946448/10000000000:ℝ)) (B:=(10019208675/10000000000:ℝ)) h23
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h25 := euler_block_pair_composite h24 (by norm_num)
  have h26 := euler_block_pair_composite h25 (by norm_num)
  have h27 := euler_block_pair_prime (r:=(20952326/1000000:ℝ))
    (A:=(10001050472/10000000000:ℝ)) (B:=(10021392195/10000000000:ℝ)) h26
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h28 := euler_block_pair_composite h27 (by norm_num)
  have h29 := euler_block_pair_prime (r:=(21047565/1000000:ℝ))
    (A:=(10001152625/10000000000:ℝ)) (B:=(10023546633/10000000000:ℝ)) h28
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h30 := euler_block_pair_composite h29 (by norm_num)
  have h31 := euler_block_pair_composite h30 (by norm_num)
  have h32 := euler_block_pair_prime (r:=(21189620/1000000:ℝ))
    (A:=(10001252064/10000000000:ℝ)) (B:=(10025658421/10000000000:ℝ)) h31
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h33 := euler_block_pair_composite h32 (by norm_num)
  have h34 := euler_block_pair_composite h33 (by norm_num)
  have h35 := euler_block_pair_composite h34 (by norm_num)
  have h36 := euler_block_pair_prime (r:=(21377558/1000000:ℝ))
    (A:=(10001348049/10000000000:ℝ)) (B:=(10027715354/10000000000:ℝ)) h35
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h37 := euler_block_pair_composite h36 (by norm_num)
  have h38 := euler_block_pair_prime (r:=(21470910/1000000:ℝ))
    (A:=(10001442375/10000000000:ℝ)) (B:=(10029745951/10000000000:ℝ)) h37
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h39 := euler_block_pair_prime (r:=(21517434/1000000:ℝ))
    (A:=(10001535888/10000000000:ℝ)) (B:=(10031763795/10000000000:ℝ)) h38
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h40 := euler_block_pair_composite h39 (by norm_num)
  have h41 := euler_block_pair_prime (r:=(21610182/1000000:ℝ))
    (A:=(10001627805/10000000000:ℝ)) (B:=(10033756133/10000000000:ℝ)) h40
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h42 := euler_block_pair_composite h41 (by norm_num)
  have h43 := euler_block_pair_composite h42 (by norm_num)
  have h44 := euler_block_pair_composite h43 (by norm_num)
  have h45 := euler_block_pair_composite h44 (by norm_num)
  have h46 := euler_block_pair_composite h45 (by norm_num)
  have h47 := euler_block_pair_prime (r:=(21886068/1000000:ℝ))
    (A:=(10001715170/10000000000:ℝ)) (B:=(10035674351/10000000000:ℝ)) h46
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h48 := euler_block_pair_composite h47 (by norm_num)
  have h49 := euler_block_pair_composite h48 (by norm_num)
  have h50 := euler_block_pair_composite h49 (by norm_num)
  have h51 := euler_block_pair_prime (r:=(22068076/1000000:ℝ))
    (A:=(10001799687/10000000000:ℝ)) (B:=(10037545791/10000000000:ℝ)) h50
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h52 := euler_block_pair_composite h51 (by norm_num)
  have h53 := euler_block_pair_prime (r:=(22158519/1000000:ℝ))
    (A:=(10001882831/10000000000:ℝ)) (B:=(10039394723/10000000000:ℝ)) h52
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h54 := euler_block_pair_composite h53 (by norm_num)
  have h55 := euler_block_pair_composite h54 (by norm_num)
  have h56 := euler_block_pair_composite h55 (by norm_num)
  have h57 := euler_block_pair_prime (r:=(22338307/1000000:ℝ))
    (A:=(10001963329/10000000000:ℝ)) (B:=(10041199643/10000000000:ℝ)) h56
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h58 := euler_block_pair_composite h57 (by norm_num)
  have h59 := euler_block_pair_prime (r:=(22427661/1000000:ℝ))
    (A:=(10002042551/10000000000:ℝ)) (B:=(10042983368/10000000000:ℝ)) h58
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h60 := euler_block_pair_composite h59 (by norm_num)
  have h61 := euler_block_pair_composite h60 (by norm_num)
  have h62 := euler_block_pair_prime (r:=(22561028/1000000:ℝ))
    (A:=(10002119915/10000000000:ℝ)) (B:=(10044735917/10000000000:ℝ)) h61
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h63 := euler_block_pair_composite h62 (by norm_num)
  have h64 := euler_block_pair_composite h63 (by norm_num)
  exact h64

end Subcubic.EulerFinite

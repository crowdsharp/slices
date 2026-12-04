import Subcubic.EulerFinitePart07

/-! Generated exact prime-product certificates; see generate_euler_finite.py. -/
set_option maxHeartbeats 2000000
namespace Subcubic.EulerFinite

theorem block_17 :
    eulerFiniteBlock eulerPrimeOneTerm 1024 64 ≤ (10000076584/10000000000:ℝ) ∧
      eulerFiniteBlock eulerPrimeSqrtTerm 1024 64 ≤ (10003515741/10000000000:ℝ) := by
  have h0 := euler_block_pair_zero 1024
  have h1 := euler_block_pair_composite h0 (by norm_num)
  have h2 := euler_block_pair_prime (r:=(45310043/1000000:ℝ))
    (A:=(10000004748/10000000000:ℝ)) (B:=(10000215109/10000000000:ℝ)) h1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := euler_block_pair_composite h2 (by norm_num)
  have h4 := euler_block_pair_composite h3 (by norm_num)
  have h5 := euler_block_pair_composite h4 (by norm_num)
  have h6 := euler_block_pair_composite h5 (by norm_num)
  have h7 := euler_block_pair_prime (r:=(45420259/1000000:ℝ))
    (A:=(10000009450/10000000000:ℝ)) (B:=(10000428660/10000000000:ℝ)) h6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h8 := euler_block_pair_composite h7 (by norm_num)
  have h9 := euler_block_pair_composite h8 (by norm_num)
  have h10 := euler_block_pair_prime (r:=(45486261/1000000:ℝ))
    (A:=(10000014125/10000000000:ℝ)) (B:=(10000641287/10000000000:ℝ)) h9
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h11 := euler_block_pair_composite h10 (by norm_num)
  have h12 := euler_block_pair_composite h11 (by norm_num)
  have h13 := euler_block_pair_composite h12 (by norm_num)
  have h14 := euler_block_pair_composite h13 (by norm_num)
  have h15 := euler_block_pair_composite h14 (by norm_num)
  have h16 := euler_block_pair_prime (r:=(45617978/1000000:ℝ))
    (A:=(10000018746/10000000000:ℝ)) (B:=(10000852082/10000000000:ℝ)) h15
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h17 := euler_block_pair_prime (r:=(45639894/1000000:ℝ))
    (A:=(10000023358/10000000000:ℝ)) (B:=(10001062577/10000000000:ℝ)) h16
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h18 := euler_block_pair_composite h17 (by norm_num)
  have h19 := euler_block_pair_prime (r:=(45683695/1000000:ℝ))
    (A:=(10000027953/10000000000:ℝ)) (B:=(10001272472/10000000000:ℝ)) h18
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h20 := euler_block_pair_prime (r:=(45705579/1000000:ℝ))
    (A:=(10000032539/10000000000:ℝ)) (B:=(10001482070/10000000000:ℝ)) h19
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h21 := euler_block_pair_composite h20 (by norm_num)
  have h22 := euler_block_pair_composite h21 (by norm_num)
  have h23 := euler_block_pair_composite h22 (by norm_num)
  have h24 := euler_block_pair_composite h23 (by norm_num)
  have h25 := euler_block_pair_prime (r:=(45814844/1000000:ℝ))
    (A:=(10000037081/10000000000:ℝ)) (B:=(10001690176/10000000000:ℝ)) h24
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h26 := euler_block_pair_composite h25 (by norm_num)
  have h27 := euler_block_pair_composite h26 (by norm_num)
  have h28 := euler_block_pair_composite h27 (by norm_num)
  have h29 := euler_block_pair_composite h28 (by norm_num)
  have h30 := euler_block_pair_composite h29 (by norm_num)
  have h31 := euler_block_pair_prime (r:=(45945620/1000000:ℝ))
    (A:=(10000041572/10000000000:ℝ)) (B:=(10001896513/10000000000:ℝ)) h30
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h32 := euler_block_pair_prime (r:=(45967379/1000000:ℝ))
    (A:=(10000046054/10000000000:ℝ)) (B:=(10002102562/10000000000:ℝ)) h31
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h33 := euler_block_pair_composite h32 (by norm_num)
  have h34 := euler_block_pair_composite h33 (by norm_num)
  have h35 := euler_block_pair_composite h34 (by norm_num)
  have h36 := euler_block_pair_composite h35 (by norm_num)
  have h37 := euler_block_pair_composite h36 (by norm_num)
  have h38 := euler_block_pair_composite h37 (by norm_num)
  have h39 := euler_block_pair_composite h38 (by norm_num)
  have h40 := euler_block_pair_prime (r:=(46141087/1000000:ℝ))
    (A:=(10000050469/10000000000:ℝ)) (B:=(10002306296/10000000000:ℝ)) h39
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h41 := euler_block_pair_prime (r:=(46162755/1000000:ℝ))
    (A:=(10000054876/10000000000:ℝ)) (B:=(10002509747/10000000000:ℝ)) h40
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h42 := euler_block_pair_composite h41 (by norm_num)
  have h43 := euler_block_pair_composite h42 (by norm_num)
  have h44 := euler_block_pair_prime (r:=(46227697/1000000:ℝ))
    (A:=(10000059258/10000000000:ℝ)) (B:=(10002712346/10000000000:ℝ)) h43
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h45 := euler_block_pair_composite h44 (by norm_num)
  have h46 := euler_block_pair_prime (r:=(46270941/1000000:ℝ))
    (A:=(10000063624/10000000000:ℝ)) (B:=(10002914381/10000000000:ℝ)) h45
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h47 := euler_block_pair_prime (r:=(46292547/1000000:ℝ))
    (A:=(10000067982/10000000000:ℝ)) (B:=(10003116137/10000000000:ℝ)) h46
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h48 := euler_block_pair_composite h47 (by norm_num)
  have h49 := euler_block_pair_composite h48 (by norm_num)
  have h50 := euler_block_pair_composite h49 (by norm_num)
  have h51 := euler_block_pair_composite h50 (by norm_num)
  have h52 := euler_block_pair_prime (r:=(46400431/1000000:ℝ))
    (A:=(10000072299/10000000000:ℝ)) (B:=(10003316493/10000000000:ℝ)) h51
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h53 := euler_block_pair_composite h52 (by norm_num)
  have h54 := euler_block_pair_composite h53 (by norm_num)
  have h55 := euler_block_pair_composite h54 (by norm_num)
  have h56 := euler_block_pair_prime (r:=(46486557/1000000:ℝ))
    (A:=(10000076584/10000000000:ℝ)) (B:=(10003515741/10000000000:ℝ)) h55
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h57 := euler_block_pair_composite h56 (by norm_num)
  have h58 := euler_block_pair_composite h57 (by norm_num)
  have h59 := euler_block_pair_composite h58 (by norm_num)
  have h60 := euler_block_pair_composite h59 (by norm_num)
  have h61 := euler_block_pair_composite h60 (by norm_num)
  have h62 := euler_block_pair_composite h61 (by norm_num)
  have h63 := euler_block_pair_composite h62 (by norm_num)
  have h64 := euler_block_pair_composite h63 (by norm_num)
  exact h64

theorem block_18 :
    eulerFiniteBlock eulerPrimeOneTerm 1088 64 ≤ (10000063432/10000000000:ℝ) ∧
      eulerFiniteBlock eulerPrimeSqrtTerm 1088 64 ≤ (10003006421/10000000000:ℝ) := by
  have h0 := euler_block_pair_zero 1088
  have h1 := euler_block_pair_prime (r:=(46679760/1000000:ℝ))
    (A:=(10000004215/10000000000:ℝ)) (B:=(10000196718/10000000000:ℝ)) h0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := euler_block_pair_composite h1 (by norm_num)
  have h3 := euler_block_pair_composite h2 (by norm_num)
  have h4 := euler_block_pair_composite h3 (by norm_num)
  have h5 := euler_block_pair_composite h4 (by norm_num)
  have h6 := euler_block_pair_composite h5 (by norm_num)
  have h7 := euler_block_pair_composite h6 (by norm_num)
  have h8 := euler_block_pair_composite h7 (by norm_num)
  have h9 := euler_block_pair_composite h8 (by norm_num)
  have h10 := euler_block_pair_composite h9 (by norm_num)
  have h11 := euler_block_pair_composite h10 (by norm_num)
  have h12 := euler_block_pair_composite h11 (by norm_num)
  have h13 := euler_block_pair_prime (r:=(46936126/1000000:ℝ))
    (A:=(10000008338/10000000000:ℝ)) (B:=(10000390233/10000000000:ℝ)) h12
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h14 := euler_block_pair_composite h13 (by norm_num)
  have h15 := euler_block_pair_prime (r:=(46978718/1000000:ℝ))
    (A:=(10000012446/10000000000:ℝ)) (B:=(10000583226/10000000000:ℝ)) h14
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h16 := euler_block_pair_composite h15 (by norm_num)
  have h17 := euler_block_pair_composite h16 (by norm_num)
  have h18 := euler_block_pair_prime (r:=(47042533/1000000:ℝ))
    (A:=(10000016532/10000000000:ℝ)) (B:=(10000775438/10000000000:ℝ)) h17
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h19 := euler_block_pair_composite h18 (by norm_num)
  have h20 := euler_block_pair_composite h19 (by norm_num)
  have h21 := euler_block_pair_composite h20 (by norm_num)
  have h22 := euler_block_pair_prime (r:=(47127486/1000000:ℝ))
    (A:=(10000020589/10000000000:ℝ)) (B:=(10000966616/10000000000:ℝ)) h21
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h23 := euler_block_pair_composite h22 (by norm_num)
  have h24 := euler_block_pair_composite h23 (by norm_num)
  have h25 := euler_block_pair_composite h24 (by norm_num)
  have h26 := euler_block_pair_composite h25 (by norm_num)
  have h27 := euler_block_pair_composite h26 (by norm_num)
  have h28 := euler_block_pair_composite h27 (by norm_num)
  have h29 := euler_block_pair_composite h28 (by norm_num)
  have h30 := euler_block_pair_prime (r:=(47296934/1000000:ℝ))
    (A:=(10000024588/10000000000:ℝ)) (B:=(10001155749/10000000000:ℝ)) h29
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h31 := euler_block_pair_prime (r:=(47318072/1000000:ℝ))
    (A:=(10000028580/10000000000:ℝ)) (B:=(10001344633/10000000000:ℝ)) h30
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h32 := euler_block_pair_composite h31 (by norm_num)
  have h33 := euler_block_pair_prime (r:=(47360320/1000000:ℝ))
    (A:=(10000032558/10000000000:ℝ)) (B:=(10001533015/10000000000:ℝ)) h32
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h34 := euler_block_pair_composite h33 (by norm_num)
  have h35 := euler_block_pair_composite h34 (by norm_num)
  have h36 := euler_block_pair_composite h35 (by norm_num)
  have h37 := euler_block_pair_prime (r:=(47444704/1000000:ℝ))
    (A:=(10000036507/10000000000:ℝ)) (B:=(10001720397/10000000000:ℝ)) h36
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h38 := euler_block_pair_composite h37 (by norm_num)
  have h39 := euler_block_pair_composite h38 (by norm_num)
  have h40 := euler_block_pair_composite h39 (by norm_num)
  have h41 := euler_block_pair_composite h40 (by norm_num)
  have h42 := euler_block_pair_composite h41 (by norm_num)
  have h43 := euler_block_pair_composite h42 (by norm_num)
  have h44 := euler_block_pair_composite h43 (by norm_num)
  have h45 := euler_block_pair_prime (r:=(47613023/1000000:ℝ))
    (A:=(10000040401/10000000000:ℝ)) (B:=(10001905801/10000000000:ℝ)) h44
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h46 := euler_block_pair_prime (r:=(47634021/1000000:ℝ))
    (A:=(10000044288/10000000000:ℝ)) (B:=(10002090964/10000000000:ℝ)) h45
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h47 := euler_block_pair_composite h46 (by norm_num)
  have h48 := euler_block_pair_prime (r:=(47675989/1000000:ℝ))
    (A:=(10000048161/10000000000:ℝ)) (B:=(10002275641/10000000000:ℝ)) h47
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h49 := euler_block_pair_composite h48 (by norm_num)
  have h50 := euler_block_pair_composite h49 (by norm_num)
  have h51 := euler_block_pair_composite h50 (by norm_num)
  have h52 := euler_block_pair_prime (r:=(47759815/1000000:ℝ))
    (A:=(10000052007/10000000000:ℝ)) (B:=(10002459351/10000000000:ℝ)) h51
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h53 := euler_block_pair_composite h52 (by norm_num)
  have h54 := euler_block_pair_composite h53 (by norm_num)
  have h55 := euler_block_pair_prime (r:=(47822588/1000000:ℝ))
    (A:=(10000055833/10000000000:ℝ)) (B:=(10002642342/10000000000:ℝ)) h54
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h56 := euler_block_pair_composite h55 (by norm_num)
  have h57 := euler_block_pair_composite h56 (by norm_num)
  have h58 := euler_block_pair_prime (r:=(47885279/1000000:ℝ))
    (A:=(10000059639/10000000000:ℝ)) (B:=(10002824618/10000000000:ℝ)) h57
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h59 := euler_block_pair_composite h58 (by norm_num)
  have h60 := euler_block_pair_prime (r:=(47927027/1000000:ℝ))
    (A:=(10000063432/10000000000:ℝ)) (B:=(10003006421/10000000000:ℝ)) h59
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h61 := euler_block_pair_composite h60 (by norm_num)
  have h62 := euler_block_pair_composite h61 (by norm_num)
  have h63 := euler_block_pair_composite h62 (by norm_num)
  have h64 := euler_block_pair_composite h63 (by norm_num)
  exact h64

end Subcubic.EulerFinite

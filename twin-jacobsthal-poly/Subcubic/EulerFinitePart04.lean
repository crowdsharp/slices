import Subcubic.EulerFinitePart02

/-! Generated exact prime-product certificates; see generate_euler_finite.py. -/
set_option maxHeartbeats 2000000
namespace Subcubic.EulerFinite

theorem block_7 :
    eulerFiniteBlock eulerPrimeOneTerm 384 64 ≤ (10000516333/10000000000:ℝ) ∧
      eulerFiniteBlock eulerPrimeSqrtTerm 384 64 ≤ (10014925495/10000000000:ℝ) := by
  have h0 := euler_block_pair_zero 384
  have h1 := euler_block_pair_composite h0 (by norm_num)
  have h2 := euler_block_pair_prime (r:=(27802877/1000000:ℝ))
    (A:=(10000033515/10000000000:ℝ)) (B:=(10000931801/10000000000:ℝ)) h1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := euler_block_pair_composite h2 (by norm_num)
  have h4 := euler_block_pair_composite h3 (by norm_num)
  have h5 := euler_block_pair_composite h4 (by norm_num)
  have h6 := euler_block_pair_composite h5 (by norm_num)
  have h7 := euler_block_pair_composite h6 (by norm_num)
  have h8 := euler_block_pair_composite h7 (by norm_num)
  have h9 := euler_block_pair_prime (r:=(28053520/1000000:ℝ))
    (A:=(10000065848/10000000000:ℝ)) (B:=(10001838913/10000000000:ℝ)) h8
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h10 := euler_block_pair_composite h9 (by norm_num)
  have h11 := euler_block_pair_composite h10 (by norm_num)
  have h12 := euler_block_pair_composite h11 (by norm_num)
  have h13 := euler_block_pair_composite h12 (by norm_num)
  have h14 := euler_block_pair_prime (r:=(28231188/1000000:ℝ))
    (A:=(10000097374/10000000000:ℝ)) (B:=(10002729073/10000000000:ℝ)) h13
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h15 := euler_block_pair_composite h14 (by norm_num)
  have h16 := euler_block_pair_composite h15 (by norm_num)
  have h17 := euler_block_pair_composite h16 (by norm_num)
  have h18 := euler_block_pair_composite h17 (by norm_num)
  have h19 := euler_block_pair_composite h18 (by norm_num)
  have h20 := euler_block_pair_prime (r:=(28442925/1000000:ℝ))
    (A:=(10000127971/10000000000:ℝ)) (B:=(10003599562/10000000000:ℝ)) h19
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h21 := euler_block_pair_prime (r:=(28478061/1000000:ℝ))
    (A:=(10000158417/10000000000:ℝ)) (B:=(10004466905/10000000000:ℝ)) h20
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h22 := euler_block_pair_composite h21 (by norm_num)
  have h23 := euler_block_pair_composite h22 (by norm_num)
  have h24 := euler_block_pair_composite h23 (by norm_num)
  have h25 := euler_block_pair_composite h24 (by norm_num)
  have h26 := euler_block_pair_prime (r:=(28653097/1000000:ℝ))
    (A:=(10000188126/10000000000:ℝ)) (B:=(10005318511/10000000000:ℝ)) h25
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h27 := euler_block_pair_prime (r:=(28687976/1000000:ℝ))
    (A:=(10000217691/10000000000:ℝ)) (B:=(10006167084/10000000000:ℝ)) h26
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h28 := euler_block_pair_composite h27 (by norm_num)
  have h29 := euler_block_pair_prime (r:=(28757607/1000000:ℝ))
    (A:=(10000246970/10000000000:ℝ)) (B:=(10007009575/10000000000:ℝ)) h28
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h30 := euler_block_pair_prime (r:=(28792360/1000000:ℝ))
    (A:=(10000276108/10000000000:ℝ)) (B:=(10007849087/10000000000:ℝ)) h29
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h31 := euler_block_pair_composite h30 (by norm_num)
  have h32 := euler_block_pair_composite h31 (by norm_num)
  have h33 := euler_block_pair_composite h32 (by norm_num)
  have h34 := euler_block_pair_composite h33 (by norm_num)
  have h35 := euler_block_pair_prime (r:=(28965496/1000000:ℝ))
    (A:=(10000304555/10000000000:ℝ)) (B:=(10008673692/10000000000:ℝ)) h34
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h36 := euler_block_pair_composite h35 (by norm_num)
  have h37 := euler_block_pair_composite h36 (by norm_num)
  have h38 := euler_block_pair_composite h37 (by norm_num)
  have h39 := euler_block_pair_composite h38 (by norm_num)
  have h40 := euler_block_pair_composite h39 (by norm_num)
  have h41 := euler_block_pair_composite h40 (by norm_num)
  have h42 := euler_block_pair_prime (r:=(29206163/1000000:ℝ))
    (A:=(10000332076/10000000000:ℝ)) (B:=(10009478130/10000000000:ℝ)) h41
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h43 := euler_block_pair_composite h42 (by norm_num)
  have h44 := euler_block_pair_prime (r:=(29274562/1000000:ℝ))
    (A:=(10000359341/10000000000:ℝ)) (B:=(10010277003/10000000000:ℝ)) h43
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h45 := euler_block_pair_prime (r:=(29308701/1000000:ℝ))
    (A:=(10000386479/10000000000:ℝ)) (B:=(10011073149/10000000000:ℝ)) h44
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h46 := euler_block_pair_composite h45 (by norm_num)
  have h47 := euler_block_pair_prime (r:=(29376861/1000000:ℝ))
    (A:=(10000413366/10000000000:ℝ)) (B:=(10011863824/10000000000:ℝ)) h46
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h48 := euler_block_pair_composite h47 (by norm_num)
  have h49 := euler_block_pair_composite h48 (by norm_num)
  have h50 := euler_block_pair_composite h49 (by norm_num)
  have h51 := euler_block_pair_composite h50 (by norm_num)
  have h52 := euler_block_pair_composite h51 (by norm_num)
  have h53 := euler_block_pair_composite h52 (by norm_num)
  have h54 := euler_block_pair_prime (r:=(29614185/1000000:ℝ))
    (A:=(10000439401/10000000000:ℝ)) (B:=(10012635689/10000000000:ℝ)) h53
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h55 := euler_block_pair_composite h54 (by norm_num)
  have h56 := euler_block_pair_prime (r:=(29681644/1000000:ℝ))
    (A:=(10000465200/10000000000:ℝ)) (B:=(10013402358/10000000000:ℝ)) h55
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h57 := euler_block_pair_prime (r:=(29715315/1000000:ℝ))
    (A:=(10000490882/10000000000:ℝ)) (B:=(10014166481/10000000000:ℝ)) h56
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h58 := euler_block_pair_composite h57 (by norm_num)
  have h59 := euler_block_pair_prime (r:=(29782545/1000000:ℝ))
    (A:=(10000516333/10000000000:ℝ)) (B:=(10014925495/10000000000:ℝ)) h58
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h60 := euler_block_pair_composite h59 (by norm_num)
  have h61 := euler_block_pair_composite h60 (by norm_num)
  have h62 := euler_block_pair_composite h61 (by norm_num)
  have h63 := euler_block_pair_composite h62 (by norm_num)
  have h64 := euler_block_pair_composite h63 (by norm_num)
  exact h64

theorem block_8 :
    eulerFiniteBlock eulerPrimeOneTerm 448 64 ≤ (10000387691/10000000000:ℝ) ∧
      eulerFiniteBlock eulerPrimeSqrtTerm 448 64 ≤ (10012037953/10000000000:ℝ) := by
  have h0 := euler_block_pair_zero 448
  have h1 := euler_block_pair_composite h0 (by norm_num)
  have h2 := euler_block_pair_composite h1 (by norm_num)
  have h3 := euler_block_pair_composite h2 (by norm_num)
  have h4 := euler_block_pair_composite h3 (by norm_num)
  have h5 := euler_block_pair_prime (r:=(30116440/1000000:ℝ))
    (A:=(10000024339/10000000000:ℝ)) (B:=(10000732991/10000000000:ℝ)) h4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h6 := euler_block_pair_composite h5 (by norm_num)
  have h7 := euler_block_pair_prime (r:=(30182776/1000000:ℝ))
    (A:=(10000048465/10000000000:ℝ)) (B:=(10001461209/10000000000:ℝ)) h6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h8 := euler_block_pair_composite h7 (by norm_num)
  have h9 := euler_block_pair_composite h8 (by norm_num)
  have h10 := euler_block_pair_composite h9 (by norm_num)
  have h11 := euler_block_pair_prime (r:=(30315012/1000000:ℝ))
    (A:=(10000072172/10000000000:ℝ)) (B:=(10002179985/10000000000:ℝ)) h10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h12 := euler_block_pair_composite h11 (by norm_num)
  have h13 := euler_block_pair_composite h12 (by norm_num)
  have h14 := euler_block_pair_composite h13 (by norm_num)
  have h15 := euler_block_pair_composite h14 (by norm_num)
  have h16 := euler_block_pair_prime (r:=(30479501/1000000:ℝ))
    (A:=(10000095372/10000000000:ℝ)) (B:=(10002887229/10000000000:ℝ)) h15
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h17 := euler_block_pair_composite h16 (by norm_num)
  have h18 := euler_block_pair_composite h17 (by norm_num)
  have h19 := euler_block_pair_composite h18 (by norm_num)
  have h20 := euler_block_pair_prime (r:=(30610455/1000000:ℝ))
    (A:=(10000118177/10000000000:ℝ)) (B:=(10003585478/10000000000:ℝ)) h19
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h21 := euler_block_pair_composite h20 (by norm_num)
  have h22 := euler_block_pair_prime (r:=(30675723/1000000:ℝ))
    (A:=(10000140788/10000000000:ℝ)) (B:=(10004279324/10000000000:ℝ)) h21
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h23 := euler_block_pair_composite h22 (by norm_num)
  have h24 := euler_block_pair_composite h23 (by norm_num)
  have h25 := euler_block_pair_prime (r:=(30773365/1000000:ℝ))
    (A:=(10000163114/10000000000:ℝ)) (B:=(10004966630/10000000000:ℝ)) h24
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h26 := euler_block_pair_composite h25 (by norm_num)
  have h27 := euler_block_pair_composite h26 (by norm_num)
  have h28 := euler_block_pair_prime (r:=(30870698/1000000:ℝ))
    (A:=(10000185159/10000000000:ℝ)) (B:=(10005647497/10000000000:ℝ)) h27
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h29 := euler_block_pair_composite h28 (by norm_num)
  have h30 := euler_block_pair_composite h29 (by norm_num)
  have h31 := euler_block_pair_composite h30 (by norm_num)
  have h32 := euler_block_pair_composite h31 (by norm_num)
  have h33 := euler_block_pair_composite h32 (by norm_num)
  have h34 := euler_block_pair_composite h33 (by norm_num)
  have h35 := euler_block_pair_prime (r:=(31096623/1000000:ℝ))
    (A:=(10000206570/10000000000:ℝ)) (B:=(10006313667/10000000000:ℝ)) h34
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h36 := euler_block_pair_composite h35 (by norm_num)
  have h37 := euler_block_pair_prime (r:=(31160872/1000000:ℝ))
    (A:=(10000227805/10000000000:ℝ)) (B:=(10006975766/10000000000:ℝ)) h36
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h38 := euler_block_pair_composite h37 (by norm_num)
  have h39 := euler_block_pair_composite h38 (by norm_num)
  have h40 := euler_block_pair_prime (r:=(31256999/1000000:ℝ))
    (A:=(10000248780/10000000000:ℝ)) (B:=(10007631815/10000000000:ℝ)) h39
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h41 := euler_block_pair_composite h40 (by norm_num)
  have h42 := euler_block_pair_composite h41 (by norm_num)
  have h43 := euler_block_pair_prime (r:=(31352830/1000000:ℝ))
    (A:=(10000269500/10000000000:ℝ)) (B:=(10008281905/10000000000:ℝ)) h42
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h44 := euler_block_pair_composite h43 (by norm_num)
  have h45 := euler_block_pair_composite h44 (by norm_num)
  have h46 := euler_block_pair_composite h45 (by norm_num)
  have h47 := euler_block_pair_prime (r:=(31480152/1000000:ℝ))
    (A:=(10000289887/10000000000:ℝ)) (B:=(10008924175/10000000000:ℝ)) h46
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h48 := euler_block_pair_composite h47 (by norm_num)
  have h49 := euler_block_pair_composite h48 (by norm_num)
  have h50 := euler_block_pair_prime (r:=(31575306/1000000:ℝ))
    (A:=(10000310029/10000000000:ℝ)) (B:=(10009560693/10000000000:ℝ)) h49
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h51 := euler_block_pair_composite h50 (by norm_num)
  have h52 := euler_block_pair_composite h51 (by norm_num)
  have h53 := euler_block_pair_composite h52 (by norm_num)
  have h54 := euler_block_pair_composite h53 (by norm_num)
  have h55 := euler_block_pair_composite h54 (by norm_num)
  have h56 := euler_block_pair_prime (r:=(31764760/1000000:ℝ))
    (A:=(10000329694/10000000000:ℝ)) (B:=(10010185922/10000000000:ℝ)) h55
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h57 := euler_block_pair_composite h56 (by norm_num)
  have h58 := euler_block_pair_prime (r:=(31827660/1000000:ℝ))
    (A:=(10000349204/10000000000:ℝ)) (B:=(10010807488/10000000000:ℝ)) h57
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h59 := euler_block_pair_composite h58 (by norm_num)
  have h60 := euler_block_pair_composite h59 (by norm_num)
  have h61 := euler_block_pair_prime (r:=(31921779/1000000:ℝ))
    (A:=(10000368485/10000000000:ℝ)) (B:=(10011423607/10000000000:ℝ)) h60
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h62 := euler_block_pair_prime (r:=(31953090/1000000:ℝ))
    (A:=(10000387691/10000000000:ℝ)) (B:=(10012037953/10000000000:ℝ)) h61
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h63 := euler_block_pair_composite h62 (by norm_num)
  have h64 := euler_block_pair_composite h63 (by norm_num)
  exact h64

end Subcubic.EulerFinite

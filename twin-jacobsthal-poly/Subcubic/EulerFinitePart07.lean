import Subcubic.EulerFinitePart05

/-! Generated exact prime-product certificates; see generate_euler_finite.py. -/
set_option maxHeartbeats 2000000
namespace Subcubic.EulerFinite

theorem block_13 :
    eulerFiniteBlock eulerPrimeOneTerm 768 64 ≤ (10000149190/10000000000:ℝ) ∧
      eulerFiniteBlock eulerPrimeSqrtTerm 768 64 ≤ (10005961349/10000000000:ℝ) := by
  have h0 := euler_block_pair_zero 768
  have h1 := euler_block_pair_composite h0 (by norm_num)
  have h2 := euler_block_pair_composite h1 (by norm_num)
  have h3 := euler_block_pair_prime (r:=(39281038/1000000:ℝ))
    (A:=(10000008406/10000000000:ℝ)) (B:=(10000330190/10000000000:ℝ)) h2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := euler_block_pair_composite h3 (by norm_num)
  have h5 := euler_block_pair_composite h4 (by norm_num)
  have h6 := euler_block_pair_prime (r:=(39357337/1000000:ℝ))
    (A:=(10000016747/10000000000:ℝ)) (B:=(10000658473/10000000000:ℝ)) h5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h7 := euler_block_pair_composite h6 (by norm_num)
  have h8 := euler_block_pair_prime (r:=(39408120/1000000:ℝ))
    (A:=(10000025045/10000000000:ℝ)) (B:=(10000985499/10000000000:ℝ)) h7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h9 := euler_block_pair_composite h8 (by norm_num)
  have h10 := euler_block_pair_composite h9 (by norm_num)
  have h11 := euler_block_pair_prime (r:=(39484174/1000000:ℝ))
    (A:=(10000033280/10000000000:ℝ)) (B:=(10001310648/10000000000:ℝ)) h10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h12 := euler_block_pair_composite h11 (by norm_num)
  have h13 := euler_block_pair_composite h12 (by norm_num)
  have h14 := euler_block_pair_composite h13 (by norm_num)
  have h15 := euler_block_pair_prime (r:=(39585350/1000000:ℝ))
    (A:=(10000041431/10000000000:ℝ)) (B:=(10001633320/10000000000:ℝ)) h14
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h16 := euler_block_pair_composite h15 (by norm_num)
  have h17 := euler_block_pair_prime (r:=(39635842/1000000:ℝ))
    (A:=(10000049540/10000000000:ℝ)) (B:=(10001954770/10000000000:ℝ)) h16
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h18 := euler_block_pair_composite h17 (by norm_num)
  have h19 := euler_block_pair_composite h18 (by norm_num)
  have h20 := euler_block_pair_composite h19 (by norm_num)
  have h21 := euler_block_pair_prime (r:=(39736632/1000000:ℝ))
    (A:=(10000057567/10000000000:ℝ)) (B:=(10002273790/10000000000:ℝ)) h20
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h22 := euler_block_pair_composite h21 (by norm_num)
  have h23 := euler_block_pair_prime (r:=(39786932/1000000:ℝ))
    (A:=(10000065554/10000000000:ℝ)) (B:=(10002591611/10000000000:ℝ)) h22
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h24 := euler_block_pair_composite h23 (by norm_num)
  have h25 := euler_block_pair_composite h24 (by norm_num)
  have h26 := euler_block_pair_composite h25 (by norm_num)
  have h27 := euler_block_pair_composite h26 (by norm_num)
  have h28 := euler_block_pair_composite h27 (by norm_num)
  have h29 := euler_block_pair_composite h28 (by norm_num)
  have h30 := euler_block_pair_prime (r:=(39962482/1000000:ℝ))
    (A:=(10000073401/10000000000:ℝ)) (B:=(10002905270/10000000000:ℝ)) h29
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h31 := euler_block_pair_composite h30 (by norm_num)
  have h32 := euler_block_pair_prime (r:=(40012498/1000000:ℝ))
    (A:=(10000081209/10000000000:ℝ)) (B:=(10003217764/10000000000:ℝ)) h31
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h33 := euler_block_pair_composite h32 (by norm_num)
  have h34 := euler_block_pair_composite h33 (by norm_num)
  have h35 := euler_block_pair_prime (r:=(40087404/1000000:ℝ))
    (A:=(10000088959/10000000000:ℝ)) (B:=(10003528518/10000000000:ℝ)) h34
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h36 := euler_block_pair_prime (r:=(40112342/1000000:ℝ))
    (A:=(10000096690/10000000000:ℝ)) (B:=(10003838702/10000000000:ℝ)) h35
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h37 := euler_block_pair_composite h36 (by norm_num)
  have h38 := euler_block_pair_prime (r:=(40162171/1000000:ℝ))
    (A:=(10000104382/10000000000:ℝ)) (B:=(10004147742/10000000000:ℝ)) h37
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h39 := euler_block_pair_composite h38 (by norm_num)
  have h40 := euler_block_pair_composite h39 (by norm_num)
  have h41 := euler_block_pair_prime (r:=(40236799/1000000:ℝ))
    (A:=(10000112018/10000000000:ℝ)) (B:=(10004455075/10000000000:ℝ)) h40
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h42 := euler_block_pair_prime (r:=(40261644/1000000:ℝ))
    (A:=(10000119635/10000000000:ℝ)) (B:=(10004761848/10000000000:ℝ)) h41
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h43 := euler_block_pair_composite h42 (by norm_num)
  have h44 := euler_block_pair_composite h43 (by norm_num)
  have h45 := euler_block_pair_prime (r:=(40336088/1000000:ℝ))
    (A:=(10000127196/10000000000:ℝ)) (B:=(10005066935/10000000000:ℝ)) h44
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h46 := euler_block_pair_composite h45 (by norm_num)
  have h47 := euler_block_pair_composite h46 (by norm_num)
  have h48 := euler_block_pair_composite h47 (by norm_num)
  have h49 := euler_block_pair_composite h48 (by norm_num)
  have h50 := euler_block_pair_prime (r:=(40459856/1000000:ℝ))
    (A:=(10000134664/10000000000:ℝ)) (B:=(10005369238/10000000000:ℝ)) h49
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
  have h59 := euler_block_pair_composite h58 (by norm_num)
  have h60 := euler_block_pair_prime (r:=(40706264/1000000:ℝ))
    (A:=(10000141953/10000000000:ℝ)) (B:=(10005666092/10000000000:ℝ)) h59
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h61 := euler_block_pair_composite h60 (by norm_num)
  have h62 := euler_block_pair_composite h61 (by norm_num)
  have h63 := euler_block_pair_prime (r:=(40779897/1000000:ℝ))
    (A:=(10000149190/10000000000:ℝ)) (B:=(10005961349/10000000000:ℝ)) h62
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h64 := euler_block_pair_composite h63 (by norm_num)
  exact h64

theorem block_14 :
    eulerFiniteBlock eulerPrimeOneTerm 832 64 ≤ (10000113560/10000000000:ℝ) ∧
      eulerFiniteBlock eulerPrimeSqrtTerm 832 64 ≤ (10004724345/10000000000:ℝ) := by
  have h0 := euler_block_pair_zero 832
  have h1 := euler_block_pair_prime (r:=(40828911/1000000:ℝ))
    (A:=(10000007202/10000000000:ℝ)) (B:=(10000294027/10000000000:ℝ)) h0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := euler_block_pair_prime (r:=(40853396/1000000:ℝ))
    (A:=(10000014387/10000000000:ℝ)) (B:=(10000587535/10000000000:ℝ)) h1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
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
  have h13 := euler_block_pair_composite h12 (by norm_num)
  have h14 := euler_block_pair_prime (r:=(41146081/1000000:ℝ))
    (A:=(10000021369/10000000000:ℝ)) (B:=(10000874830/10000000000:ℝ)) h13
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h15 := euler_block_pair_composite h14 (by norm_num)
  have h16 := euler_block_pair_prime (r:=(41194659/1000000:ℝ))
    (A:=(10000028319/10000000000:ℝ)) (B:=(10001161117/10000000000:ℝ)) h15
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h17 := euler_block_pair_prime (r:=(41218927/1000000:ℝ))
    (A:=(10000035252/10000000000:ℝ)) (B:=(10001446907/10000000000:ℝ)) h16
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h18 := euler_block_pair_composite h17 (by norm_num)
  have h19 := euler_block_pair_composite h18 (by norm_num)
  have h20 := euler_block_pair_composite h19 (by norm_num)
  have h21 := euler_block_pair_composite h20 (by norm_num)
  have h22 := euler_block_pair_prime (r:=(41340053/1000000:ℝ))
    (A:=(10000042104/10000000000:ℝ)) (B:=(10001730199/10000000000:ℝ)) h21
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h23 := euler_block_pair_composite h22 (by norm_num)
  have h24 := euler_block_pair_composite h23 (by norm_num)
  have h25 := euler_block_pair_composite h24 (by norm_num)
  have h26 := euler_block_pair_composite h25 (by norm_num)
  have h27 := euler_block_pair_composite h26 (by norm_num)
  have h28 := euler_block_pair_prime (r:=(41484937/1000000:ℝ))
    (A:=(10000048861/10000000000:ℝ)) (B:=(10002010540/10000000000:ℝ)) h27
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h29 := euler_block_pair_prime (r:=(41509035/1000000:ℝ))
    (A:=(10000055602/10000000000:ℝ)) (B:=(10002290401/10000000000:ℝ)) h28
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h30 := euler_block_pair_composite h29 (by norm_num)
  have h31 := euler_block_pair_composite h30 (by norm_num)
  have h32 := euler_block_pair_composite h31 (by norm_num)
  have h33 := euler_block_pair_composite h32 (by norm_num)
  have h34 := euler_block_pair_prime (r:=(41629316/1000000:ℝ))
    (A:=(10000062266/10000000000:ℝ)) (B:=(10002567850/10000000000:ℝ)) h33
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h35 := euler_block_pair_composite h34 (by norm_num)
  have h36 := euler_block_pair_composite h35 (by norm_num)
  have h37 := euler_block_pair_composite h36 (by norm_num)
  have h38 := euler_block_pair_prime (r:=(41725292/1000000:ℝ))
    (A:=(10000068869/10000000000:ℝ)) (B:=(10002843396/10000000000:ℝ)) h37
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h39 := euler_block_pair_composite h38 (by norm_num)
  have h40 := euler_block_pair_composite h39 (by norm_num)
  have h41 := euler_block_pair_prime (r:=(41797129/1000000:ℝ))
    (A:=(10000075426/10000000000:ℝ)) (B:=(10003117530/10000000000:ℝ)) h40
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h42 := euler_block_pair_composite h41 (by norm_num)
  have h43 := euler_block_pair_composite h42 (by norm_num)
  have h44 := euler_block_pair_prime (r:=(41868842/1000000:ℝ))
    (A:=(10000081939/10000000000:ℝ)) (B:=(10003390265/10000000000:ℝ)) h43
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h45 := euler_block_pair_composite h44 (by norm_num)
  have h46 := euler_block_pair_composite h45 (by norm_num)
  have h47 := euler_block_pair_prime (r:=(41940433/1000000:ℝ))
    (A:=(10000088407/10000000000:ℝ)) (B:=(10003661613/10000000000:ℝ)) h46
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h48 := euler_block_pair_composite h47 (by norm_num)
  have h49 := euler_block_pair_composite h48 (by norm_num)
  have h50 := euler_block_pair_composite h49 (by norm_num)
  have h51 := euler_block_pair_composite h50 (by norm_num)
  have h52 := euler_block_pair_composite h51 (by norm_num)
  have h53 := euler_block_pair_composite h52 (by norm_num)
  have h54 := euler_block_pair_composite h53 (by norm_num)
  have h55 := euler_block_pair_composite h54 (by norm_num)
  have h56 := euler_block_pair_prime (r:=(42154477/1000000:ℝ))
    (A:=(10000094745/10000000000:ℝ)) (B:=(10003928854/10000000000:ℝ)) h55
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h57 := euler_block_pair_composite h56 (by norm_num)
  have h58 := euler_block_pair_composite h57 (by norm_num)
  have h59 := euler_block_pair_prime (r:=(42225584/1000000:ℝ))
    (A:=(10000101040/10000000000:ℝ)) (B:=(10004194754/10000000000:ℝ)) h58
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h60 := euler_block_pair_composite h59 (by norm_num)
  have h61 := euler_block_pair_prime (r:=(42272922/1000000:ℝ))
    (A:=(10000107307/10000000000:ℝ)) (B:=(10004459768/10000000000:ℝ)) h60
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h62 := euler_block_pair_prime (r:=(42296571/1000000:ℝ))
    (A:=(10000113560/10000000000:ℝ)) (B:=(10004724345/10000000000:ℝ)) h61
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h63 := euler_block_pair_composite h62 (by norm_num)
  have h64 := euler_block_pair_composite h63 (by norm_num)
  exact h64

end Subcubic.EulerFinite

import Subcubic.EulerFinitePart12

/-! Generated exact prime-product certificates; see generate_euler_finite.py. -/
set_option maxHeartbeats 2000000
namespace Subcubic.EulerFinite

theorem block_27 :
    eulerFiniteBlock eulerPrimeOneTerm 1664 64 ≤ (10000024426/10000000000:ℝ) ∧
      eulerFiniteBlock eulerPrimeSqrtTerm 1664 64 ≤ (10001421070/10000000000:ℝ) := by
  have h0 := euler_block_pair_zero 1664
  have h1 := euler_block_pair_prime (r:=(57714816/1000000:ℝ))
    (A:=(10000001804/10000000000:ℝ)) (B:=(10000104064/10000000000:ℝ)) h0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := euler_block_pair_composite h1 (by norm_num)
  have h3 := euler_block_pair_composite h2 (by norm_num)
  have h4 := euler_block_pair_composite h3 (by norm_num)
  have h5 := euler_block_pair_composite h4 (by norm_num)
  have h6 := euler_block_pair_composite h5 (by norm_num)
  have h7 := euler_block_pair_prime (r:=(57818682/1000000:ℝ))
    (A:=(10000003595/10000000000:ℝ)) (B:=(10000207569/10000000000:ℝ)) h6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h8 := euler_block_pair_composite h7 (by norm_num)
  have h9 := euler_block_pair_prime (r:=(57853262/1000000:ℝ))
    (A:=(10000005381/10000000000:ℝ)) (B:=(10000310890/10000000000:ℝ)) h8
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h10 := euler_block_pair_composite h9 (by norm_num)
  have h11 := euler_block_pair_composite h10 (by norm_num)
  have h12 := euler_block_pair_composite h11 (by norm_num)
  have h13 := euler_block_pair_composite h12 (by norm_num)
  have h14 := euler_block_pair_composite h13 (by norm_num)
  have h15 := euler_block_pair_prime (r:=(57956880/1000000:ℝ))
    (A:=(10000007155/10000000000:ℝ)) (B:=(10000413658/10000000000:ℝ)) h14
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h16 := euler_block_pair_prime (r:=(57974132/1000000:ℝ))
    (A:=(10000008927/10000000000:ℝ)) (B:=(10000516336/10000000000:ℝ)) h15
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h17 := euler_block_pair_composite h16 (by norm_num)
  have h18 := euler_block_pair_composite h17 (by norm_num)
  have h19 := euler_block_pair_composite h18 (by norm_num)
  have h20 := euler_block_pair_composite h19 (by norm_num)
  have h21 := euler_block_pair_prime (r:=(58060313/1000000:ℝ))
    (A:=(10000010688/10000000000:ℝ)) (B:=(10000618558/10000000000:ℝ)) h20
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h22 := euler_block_pair_prime (r:=(58077534/1000000:ℝ))
    (A:=(10000012447/10000000000:ℝ)) (B:=(10000720690/10000000000:ℝ)) h21
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h23 := euler_block_pair_composite h22 (by norm_num)
  have h24 := euler_block_pair_composite h23 (by norm_num)
  have h25 := euler_block_pair_composite h24 (by norm_num)
  have h26 := euler_block_pair_composite h25 (by norm_num)
  have h27 := euler_block_pair_composite h26 (by norm_num)
  have h28 := euler_block_pair_composite h27 (by norm_num)
  have h29 := euler_block_pair_composite h28 (by norm_num)
  have h30 := euler_block_pair_prime (r:=(58215118/1000000:ℝ))
    (A:=(10000014189/10000000000:ℝ)) (B:=(10000822101/10000000000:ℝ)) h29
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h31 := euler_block_pair_prime (r:=(58232293/1000000:ℝ))
    (A:=(10000015929/10000000000:ℝ)) (B:=(10000923423/10000000000:ℝ)) h30
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h32 := euler_block_pair_composite h31 (by norm_num)
  have h33 := euler_block_pair_composite h32 (by norm_num)
  have h34 := euler_block_pair_composite h33 (by norm_num)
  have h35 := euler_block_pair_composite h34 (by norm_num)
  have h36 := euler_block_pair_composite h35 (by norm_num)
  have h37 := euler_block_pair_composite h36 (by norm_num)
  have h38 := euler_block_pair_composite h37 (by norm_num)
  have h39 := euler_block_pair_prime (r:=(58369512/1000000:ℝ))
    (A:=(10000017653/10000000000:ℝ)) (B:=(10001024033/10000000000:ℝ)) h38
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h40 := euler_block_pair_composite h39 (by norm_num)
  have h41 := euler_block_pair_composite h40 (by norm_num)
  have h42 := euler_block_pair_prime (r:=(58420886/1000000:ℝ))
    (A:=(10000019371/10000000000:ℝ)) (B:=(10001124379/10000000000:ℝ)) h41
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h43 := euler_block_pair_composite h42 (by norm_num)
  have h44 := euler_block_pair_composite h43 (by norm_num)
  have h45 := euler_block_pair_composite h44 (by norm_num)
  have h46 := euler_block_pair_composite h45 (by norm_num)
  have h47 := euler_block_pair_composite h46 (by norm_num)
  have h48 := euler_block_pair_composite h47 (by norm_num)
  have h49 := euler_block_pair_composite h48 (by norm_num)
  have h50 := euler_block_pair_composite h49 (by norm_num)
  have h51 := euler_block_pair_composite h50 (by norm_num)
  have h52 := euler_block_pair_prime (r:=(58591808/1000000:ℝ))
    (A:=(10000021069/10000000000:ℝ)) (B:=(10001223850/10000000000:ℝ)) h51
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h53 := euler_block_pair_composite h52 (by norm_num)
  have h54 := euler_block_pair_composite h53 (by norm_num)
  have h55 := euler_block_pair_composite h54 (by norm_num)
  have h56 := euler_block_pair_composite h55 (by norm_num)
  have h57 := euler_block_pair_composite h56 (by norm_num)
  have h58 := euler_block_pair_composite h57 (by norm_num)
  have h59 := euler_block_pair_composite h58 (by norm_num)
  have h60 := euler_block_pair_prime (r:=(58728187/1000000:ℝ))
    (A:=(10000022751/10000000000:ℝ)) (B:=(10001322631/10000000000:ℝ)) h59
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h61 := euler_block_pair_composite h60 (by norm_num)
  have h62 := euler_block_pair_composite h61 (by norm_num)
  have h63 := euler_block_pair_composite h62 (by norm_num)
  have h64 := euler_block_pair_prime (r:=(58796258/1000000:ℝ))
    (A:=(10000024426/10000000000:ℝ)) (B:=(10001421070/10000000000:ℝ)) h63
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact h64

theorem block_28 :
    eulerFiniteBlock eulerPrimeOneTerm 1728 64 ≤ (10000030641/10000000000:ℝ) ∧
      eulerFiniteBlock eulerPrimeSqrtTerm 1728 64 ≤ (10001818016/10000000000:ℝ) := by
  have h0 := euler_block_pair_zero 1728
  have h1 := euler_block_pair_composite h0 (by norm_num)
  have h2 := euler_block_pair_prime (r:=(58830264/1000000:ℝ))
    (A:=(10000001671/10000000000:ℝ)) (B:=(10000098255/10000000000:ℝ)) h1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := euler_block_pair_prime (r:=(58847259/1000000:ℝ))
    (A:=(10000003340/10000000000:ℝ)) (B:=(10000196426/10000000000:ℝ)) h2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := euler_block_pair_composite h3 (by norm_num)
  have h5 := euler_block_pair_prime (r:=(58881236/1000000:ℝ))
    (A:=(10000005005/10000000000:ℝ)) (B:=(10000294428/10000000000:ℝ)) h4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h6 := euler_block_pair_prime (r:=(58898217/1000000:ℝ))
    (A:=(10000006668/10000000000:ℝ)) (B:=(10000392346/10000000000:ℝ)) h5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h7 := euler_block_pair_composite h6 (by norm_num)
  have h8 := euler_block_pair_composite h7 (by norm_num)
  have h9 := euler_block_pair_composite h8 (by norm_num)
  have h10 := euler_block_pair_composite h9 (by norm_num)
  have h11 := euler_block_pair_composite h10 (by norm_num)
  have h12 := euler_block_pair_composite h11 (by norm_num)
  have h13 := euler_block_pair_composite h12 (by norm_num)
  have h14 := euler_block_pair_composite h13 (by norm_num)
  have h15 := euler_block_pair_composite h14 (by norm_num)
  have h16 := euler_block_pair_composite h15 (by norm_num)
  have h17 := euler_block_pair_prime (r:=(59084684/1000000:ℝ))
    (A:=(10000008310/10000000000:ℝ)) (B:=(10000489341/10000000000:ℝ)) h16
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h18 := euler_block_pair_composite h17 (by norm_num)
  have h19 := euler_block_pair_composite h18 (by norm_num)
  have h20 := euler_block_pair_composite h19 (by norm_num)
  have h21 := euler_block_pair_prime (r:=(59152345/1000000:ℝ))
    (A:=(10000009945/10000000000:ℝ)) (B:=(10000586004/10000000000:ℝ)) h20
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h22 := euler_block_pair_composite h21 (by norm_num)
  have h23 := euler_block_pair_composite h22 (by norm_num)
  have h24 := euler_block_pair_composite h23 (by norm_num)
  have h25 := euler_block_pair_composite h24 (by norm_num)
  have h26 := euler_block_pair_composite h25 (by norm_num)
  have h27 := euler_block_pair_prime (r:=(59253691/1000000:ℝ))
    (A:=(10000011568/10000000000:ℝ)) (B:=(10000682173/10000000000:ℝ)) h26
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h28 := euler_block_pair_composite h27 (by norm_num)
  have h29 := euler_block_pair_composite h28 (by norm_num)
  have h30 := euler_block_pair_prime (r:=(59304300/1000000:ℝ))
    (A:=(10000013186/10000000000:ℝ)) (B:=(10000778097/10000000000:ℝ)) h29
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h31 := euler_block_pair_composite h30 (by norm_num)
  have h32 := euler_block_pair_composite h31 (by norm_num)
  have h33 := euler_block_pair_composite h32 (by norm_num)
  have h34 := euler_block_pair_composite h33 (by norm_num)
  have h35 := euler_block_pair_prime (r:=(59388551/1000000:ℝ))
    (A:=(10000014795/10000000000:ℝ)) (B:=(10000873614/10000000000:ℝ)) h34
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h36 := euler_block_pair_prime (r:=(59405386/1000000:ℝ))
    (A:=(10000016402/10000000000:ℝ)) (B:=(10000969051/10000000000:ℝ)) h35
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h37 := euler_block_pair_composite h36 (by norm_num)
  have h38 := euler_block_pair_prime (r:=(59439044/1000000:ℝ))
    (A:=(10000018005/10000000000:ℝ)) (B:=(10001064327/10000000000:ℝ)) h37
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h39 := euler_block_pair_composite h38 (by norm_num)
  have h40 := euler_block_pair_composite h39 (by norm_num)
  have h41 := euler_block_pair_prime (r:=(59489494/1000000:ℝ))
    (A:=(10000019603/10000000000:ℝ)) (B:=(10001159361/10000000000:ℝ)) h40
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h42 := euler_block_pair_prime (r:=(59506302/1000000:ℝ))
    (A:=(10000021199/10000000000:ℝ)) (B:=(10001254316/10000000000:ℝ)) h41
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h43 := euler_block_pair_composite h42 (by norm_num)
  have h44 := euler_block_pair_composite h43 (by norm_num)
  have h45 := euler_block_pair_prime (r:=(59556695/1000000:ℝ))
    (A:=(10000022790/10000000000:ℝ)) (B:=(10001349031/10000000000:ℝ)) h44
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h46 := euler_block_pair_composite h45 (by norm_num)
  have h47 := euler_block_pair_composite h46 (by norm_num)
  have h48 := euler_block_pair_composite h47 (by norm_num)
  have h49 := euler_block_pair_composite h48 (by norm_num)
  have h50 := euler_block_pair_prime (r:=(59640590/1000000:ℝ))
    (A:=(10000024372/10000000000:ℝ)) (B:=(10001443347/10000000000:ℝ)) h49
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h51 := euler_block_pair_prime (r:=(59657354/1000000:ℝ))
    (A:=(10000025952/10000000000:ℝ)) (B:=(10001537585/10000000000:ℝ)) h50
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h52 := euler_block_pair_composite h51 (by norm_num)
  have h53 := euler_block_pair_composite h52 (by norm_num)
  have h54 := euler_block_pair_composite h53 (by norm_num)
  have h55 := euler_block_pair_composite h54 (by norm_num)
  have h56 := euler_block_pair_composite h55 (by norm_num)
  have h57 := euler_block_pair_prime (r:=(59757844/1000000:ℝ))
    (A:=(10000027521/10000000000:ℝ)) (B:=(10001631349/10000000000:ℝ)) h56
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h58 := euler_block_pair_composite h57 (by norm_num)
  have h59 := euler_block_pair_composite h58 (by norm_num)
  have h60 := euler_block_pair_composite h59 (by norm_num)
  have h61 := euler_block_pair_composite h60 (by norm_num)
  have h62 := euler_block_pair_prime (r:=(59841457/1000000:ℝ))
    (A:=(10000029082/10000000000:ℝ)) (B:=(10001724721/10000000000:ℝ)) h61
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h63 := euler_block_pair_prime (r:=(59858165/1000000:ℝ))
    (A:=(10000030641/10000000000:ℝ)) (B:=(10001818016/10000000000:ℝ)) h62
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h64 := euler_block_pair_composite h63 (by norm_num)
  exact h64

end Subcubic.EulerFinite

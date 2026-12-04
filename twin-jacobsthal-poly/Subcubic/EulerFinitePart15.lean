import Subcubic.EulerFinitePart13

/-! Generated exact prime-product certificates; see generate_euler_finite.py. -/
set_option maxHeartbeats 2000000
namespace Subcubic.EulerFinite

theorem block_29 :
    eulerFiniteBlock eulerPrimeOneTerm 1792 64 ≤ (10000024007/10000000000:ℝ) ∧
      eulerFiniteBlock eulerPrimeSqrtTerm 1792 64 ≤ (10001450345/10000000000:ℝ) := by
  have h0 := euler_block_pair_zero 1792
  have h1 := euler_block_pair_composite h0 (by norm_num)
  have h2 := euler_block_pair_composite h1 (by norm_num)
  have h3 := euler_block_pair_composite h2 (by norm_num)
  have h4 := euler_block_pair_prime (r:=(59941638/1000000:ℝ))
    (A:=(10000001550/10000000000:ℝ)) (B:=(10000092890/10000000000:ℝ)) h3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := euler_block_pair_composite h4 (by norm_num)
  have h6 := euler_block_pair_composite h5 (by norm_num)
  have h7 := euler_block_pair_composite h6 (by norm_num)
  have h8 := euler_block_pair_composite h7 (by norm_num)
  have h9 := euler_block_pair_composite h8 (by norm_num)
  have h10 := euler_block_pair_composite h9 (by norm_num)
  have h11 := euler_block_pair_prime (r:=(60058305/1000000:ℝ))
    (A:=(10000003088/10000000000:ℝ)) (B:=(10000185240/10000000000:ℝ)) h10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h12 := euler_block_pair_composite h11 (by norm_num)
  have h13 := euler_block_pair_composite h12 (by norm_num)
  have h14 := euler_block_pair_prime (r:=(60108235/1000000:ℝ))
    (A:=(10000004621/10000000000:ℝ)) (B:=(10000277361/10000000000:ℝ)) h13
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h15 := euler_block_pair_composite h14 (by norm_num)
  have h16 := euler_block_pair_prime (r:=(60141499/1000000:ℝ))
    (A:=(10000006151/10000000000:ℝ)) (B:=(10000369330/10000000000:ℝ)) h15
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h17 := euler_block_pair_composite h16 (by norm_num)
  have h18 := euler_block_pair_composite h17 (by norm_num)
  have h19 := euler_block_pair_prime (r:=(60191361/1000000:ℝ))
    (A:=(10000007676/10000000000:ℝ)) (B:=(10000461071/10000000000:ℝ)) h18
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h20 := euler_block_pair_composite h19 (by norm_num)
  have h21 := euler_block_pair_composite h20 (by norm_num)
  have h22 := euler_block_pair_composite h21 (by norm_num)
  have h23 := euler_block_pair_prime (r:=(60257779/1000000:ℝ))
    (A:=(10000009194/10000000000:ℝ)) (B:=(10000552510/10000000000:ℝ)) h22
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h24 := euler_block_pair_composite h23 (by norm_num)
  have h25 := euler_block_pair_composite h24 (by norm_num)
  have h26 := euler_block_pair_prime (r:=(60307545/1000000:ℝ))
    (A:=(10000010707/10000000000:ℝ)) (B:=(10000643724/10000000000:ℝ)) h25
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h27 := euler_block_pair_composite h26 (by norm_num)
  have h28 := euler_block_pair_composite h27 (by norm_num)
  have h29 := euler_block_pair_prime (r:=(60357269/1000000:ℝ))
    (A:=(10000012215/10000000000:ℝ)) (B:=(10000734713/10000000000:ℝ)) h28
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h30 := euler_block_pair_composite h29 (by norm_num)
  have h31 := euler_block_pair_composite h30 (by norm_num)
  have h32 := euler_block_pair_composite h31 (by norm_num)
  have h33 := euler_block_pair_composite h32 (by norm_num)
  have h34 := euler_block_pair_composite h33 (by norm_num)
  have h35 := euler_block_pair_composite h34 (by norm_num)
  have h36 := euler_block_pair_composite h35 (by norm_num)
  have h37 := euler_block_pair_prime (r:=(60489668/1000000:ℝ))
    (A:=(10000013710/10000000000:ℝ)) (B:=(10000825107/10000000000:ℝ)) h36
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h38 := euler_block_pair_composite h37 (by norm_num)
  have h39 := euler_block_pair_composite h38 (by norm_num)
  have h40 := euler_block_pair_composite h39 (by norm_num)
  have h41 := euler_block_pair_composite h40 (by norm_num)
  have h42 := euler_block_pair_composite h41 (by norm_num)
  have h43 := euler_block_pair_prime (r:=(60588777/1000000:ℝ))
    (A:=(10000015195/10000000000:ℝ)) (B:=(10000915059/10000000000:ℝ)) h42
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h44 := euler_block_pair_prime (r:=(60605280/1000000:ℝ))
    (A:=(10000016678/10000000000:ℝ)) (B:=(10001004938/10000000000:ℝ)) h43
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h45 := euler_block_pair_composite h44 (by norm_num)
  have h46 := euler_block_pair_prime (r:=(60638271/1000000:ℝ))
    (A:=(10000018158/10000000000:ℝ)) (B:=(10001094671/10000000000:ℝ)) h45
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h47 := euler_block_pair_composite h46 (by norm_num)
  have h48 := euler_block_pair_composite h47 (by norm_num)
  have h49 := euler_block_pair_composite h48 (by norm_num)
  have h50 := euler_block_pair_composite h49 (by norm_num)
  have h51 := euler_block_pair_composite h50 (by norm_num)
  have h52 := euler_block_pair_composite h51 (by norm_num)
  have h53 := euler_block_pair_prime (r:=(60753600/1000000:ℝ))
    (A:=(10000019627/10000000000:ℝ)) (B:=(10001183895/10000000000:ℝ)) h52
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h54 := euler_block_pair_composite h53 (by norm_num)
  have h55 := euler_block_pair_composite h54 (by norm_num)
  have h56 := euler_block_pair_prime (r:=(60802960/1000000:ℝ))
    (A:=(10000021091/10000000000:ℝ)) (B:=(10001272903/10000000000:ℝ)) h55
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h57 := euler_block_pair_composite h56 (by norm_num)
  have h58 := euler_block_pair_prime (r:=(60835844/1000000:ℝ))
    (A:=(10000022552/10000000000:ℝ)) (B:=(10001361767/10000000000:ℝ)) h57
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h59 := euler_block_pair_composite h58 (by norm_num)
  have h60 := euler_block_pair_composite h59 (by norm_num)
  have h61 := euler_block_pair_composite h60 (by norm_num)
  have h62 := euler_block_pair_prime (r:=(60901559/1000000:ℝ))
    (A:=(10000024007/10000000000:ℝ)) (B:=(10001450345/10000000000:ℝ)) h61
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h63 := euler_block_pair_composite h62 (by norm_num)
  have h64 := euler_block_pair_composite h63 (by norm_num)
  exact h64

theorem block_30 :
    eulerFiniteBlock eulerPrimeOneTerm 1856 4 ≤ (10000001447/10000000000:ℝ) ∧
      eulerFiniteBlock eulerPrimeSqrtTerm 1856 4 ≤ (10000088208/10000000000:ℝ) := by
  have h0 := euler_block_pair_zero 1856
  have h1 := euler_block_pair_composite h0 (by norm_num)
  have h2 := euler_block_pair_composite h1 (by norm_num)
  have h3 := euler_block_pair_prime (r:=(60983604/1000000:ℝ))
    (A:=(10000001447/10000000000:ℝ)) (B:=(10000088208/10000000000:ℝ)) h2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := euler_block_pair_composite h3 (by norm_num)
  exact h4

end Subcubic.EulerFinite

import Subcubic.EulerFiniteCertificates

/-! Generated exact prime-product certificates; see generate_euler_finite.py. -/
set_option maxHeartbeats 2000000
namespace Subcubic.EulerFinite

theorem block_1 :
    eulerFiniteBlock eulerPrimeOneTerm 0 64 ≤ (16354652373/10000000000:ℝ) ∧
      eulerFiniteBlock eulerPrimeSqrtTerm 0 64 ≤ (28699136577/10000000000:ℝ) := by
  have h0 := euler_block_pair_zero 0
  have h1 := euler_block_pair_prime (r:=(1732050/1000000:ℝ))
    (A:=(13333333334/10000000000:ℝ)) (B:=(15773505384/10000000000:ℝ)) h0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := euler_block_pair_prime (r:=(2236067/1000000:ℝ))
    (A:=(14666666668/10000000000:ℝ)) (B:=(19300569955/10000000000:ℝ)) h1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := euler_block_pair_prime (r:=(2645751/1000000:ℝ))
    (A:=(15365079367/10000000000:ℝ)) (B:=(21732213492/10000000000:ℝ)) h2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := euler_block_pair_composite h3 (by norm_num)
  have h5 := euler_block_pair_prime (r:=(3316624/1000000:ℝ))
    (A:=(15644444447/10000000000:ℝ)) (B:=(23042715587/10000000000:ℝ)) h4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h6 := euler_block_pair_prime (r:=(3605551/1000000:ℝ))
    (A:=(15845014248/10000000000:ℝ)) (B:=(24107865574/10000000000:ℝ)) h5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h7 := euler_block_pair_composite h6 (by norm_num)
  have h8 := euler_block_pair_prime (r:=(4123105/1000000:ℝ))
    (A:=(15961521706/10000000000:ℝ)) (B:=(24838742716/10000000000:ℝ)) h7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h9 := euler_block_pair_prime (r:=(4358898/1000000:ℝ))
    (A:=(16054863939/10000000000:ℝ)) (B:=(25471898230/10000000000:ℝ)) h8
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h10 := euler_block_pair_composite h9 (by norm_num)
  have h11 := euler_block_pair_prime (r:=(4795831/1000000:ℝ))
    (A:=(16118321900/10000000000:ℝ)) (B:=(25954739914/10000000000:ℝ)) h10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h12 := euler_block_pair_composite h11 (by norm_num)
  have h13 := euler_block_pair_composite h12 (by norm_num)
  have h14 := euler_block_pair_prime (r:=(5385164/1000000:ℝ))
    (A:=(16158022201/10000000000:ℝ)) (B:=(26299002409/10000000000:ℝ)) h13
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h15 := euler_block_pair_prime (r:=(5567764/1000000:ℝ))
    (A:=(16192770636/10000000000:ℝ)) (B:=(26613898448/10000000000:ℝ)) h14
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h16 := euler_block_pair_composite h15 (by norm_num)
  have h17 := euler_block_pair_composite h16 (by norm_num)
  have h18 := euler_block_pair_prime (r:=(6082762/1000000:ℝ))
    (A:=(16217084106/10000000000:ℝ)) (B:=(26856970578/10000000000:ℝ)) h17
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h19 := euler_block_pair_composite h18 (by norm_num)
  have h20 := euler_block_pair_prime (r:=(6403124/1000000:ℝ))
    (A:=(16236861038/10000000000:ℝ)) (B:=(27066688293/10000000000:ℝ)) h19
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h21 := euler_block_pair_prime (r:=(6557438/1000000:ℝ))
    (A:=(16254842058/10000000000:ℝ)) (B:=(27263242179/10000000000:ℝ)) h20
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h22 := euler_block_pair_composite h21 (by norm_num)
  have h23 := euler_block_pair_prime (r:=(6855654/1000000:ℝ))
    (A:=(16269878915/10000000000:ℝ)) (B:=(27436144481/10000000000:ℝ)) h22
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h24 := euler_block_pair_composite h23 (by norm_num)
  have h25 := euler_block_pair_composite h24 (by norm_num)
  have h26 := euler_block_pair_prime (r:=(7280109/1000000:ℝ))
    (A:=(16281685794/10000000000:ℝ)) (B:=(27581092356/10000000000:ℝ)) h25
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h27 := euler_block_pair_composite h26 (by norm_num)
  have h28 := euler_block_pair_composite h27 (by norm_num)
  have h29 := euler_block_pair_prime (r:=(7681145/1000000:ℝ))
    (A:=(16291201683/10000000000:ℝ)) (B:=(27704911416/10000000000:ℝ)) h28
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h30 := euler_block_pair_prime (r:=(7810249/1000000:ℝ))
    (A:=(16300103980/10000000000:ℝ)) (B:=(27823153107/10000000000:ℝ)) h29
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h31 := euler_block_pair_composite h30 (by norm_num)
  have h32 := euler_block_pair_composite h31 (by norm_num)
  have h33 := euler_block_pair_prime (r:=(8185352/1000000:ℝ))
    (A:=(16307476257/10000000000:ℝ)) (B:=(27926157334/10000000000:ℝ)) h32
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h34 := euler_block_pair_composite h33 (by norm_num)
  have h35 := euler_block_pair_prime (r:=(8426149/1000000:ℝ))
    (A:=(16314038622/10000000000:ℝ)) (B:=(28020849490/10000000000:ℝ)) h34
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h36 := euler_block_pair_prime (r:=(8544003/1000000:ℝ))
    (A:=(16320246400/10000000000:ℝ)) (B:=(28111949286/10000000000:ℝ)) h35
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h37 := euler_block_pair_composite h36 (by norm_num)
  have h38 := euler_block_pair_composite h37 (by norm_num)
  have h39 := euler_block_pair_prime (r:=(8888194/1000000:ℝ))
    (A:=(16325543462/10000000000:ℝ)) (B:=(28193047788/10000000000:ℝ)) h38
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h40 := euler_block_pair_composite h39 (by norm_num)
  have h41 := euler_block_pair_prime (r:=(9110433/1000000:ℝ))
    (A:=(16330340860/10000000000:ℝ)) (B:=(28268525574/10000000000:ℝ)) h40
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h42 := euler_block_pair_composite h41 (by norm_num)
  have h43 := euler_block_pair_composite h42 (by norm_num)
  have h44 := euler_block_pair_prime (r:=(9433981/1000000:ℝ))
    (A:=(16334511019/10000000000:ℝ)) (B:=(28336626887/10000000000:ℝ)) h43
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h45 := euler_block_pair_composite h44 (by norm_num)
  have h46 := euler_block_pair_composite h45 (by norm_num)
  have h47 := euler_block_pair_composite h46 (by norm_num)
  have h48 := euler_block_pair_prime (r:=(9848857/1000000:ℝ))
    (A:=(16338019291/10000000000:ℝ)) (B:=(28396567487/10000000000:ℝ)) h47
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h49 := euler_block_pair_composite h48 (by norm_num)
  have h50 := euler_block_pair_prime (r:=(10049875/1000000:ℝ))
    (A:=(16341254543/10000000000:ℝ)) (B:=(28453078772/10000000000:ℝ)) h49
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h51 := euler_block_pair_prime (r:=(10148891/1000000:ℝ))
    (A:=(16344365386/10000000000:ℝ)) (B:=(28508050641/10000000000:ℝ)) h50
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h52 := euler_block_pair_composite h51 (by norm_num)
  have h53 := euler_block_pair_prime (r:=(10344080/1000000:ℝ))
    (A:=(16347247482/10000000000:ℝ)) (B:=(28560050215/10000000000:ℝ)) h52
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h54 := euler_block_pair_prime (r:=(10440306/1000000:ℝ))
    (A:=(16350024793/10000000000:ℝ)) (B:=(28610708675/10000000000:ℝ)) h53
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h55 := euler_block_pair_composite h54 (by norm_num)
  have h56 := euler_block_pair_prime (r:=(10630145/1000000:ℝ))
    (A:=(16352608552/10000000000:ℝ)) (B:=(28658770627/10000000000:ℝ)) h55
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h57 := euler_block_pair_composite h56 (by norm_num)
  have h58 := euler_block_pair_composite h57 (by norm_num)
  have h59 := euler_block_pair_composite h58 (by norm_num)
  have h60 := euler_block_pair_composite h59 (by norm_num)
  have h61 := euler_block_pair_composite h60 (by norm_num)
  have h62 := euler_block_pair_composite h61 (by norm_num)
  have h63 := euler_block_pair_prime (r:=(11269427/1000000:ℝ))
    (A:=(16354652373/10000000000:ℝ)) (B:=(28699136577/10000000000:ℝ)) h62
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h64 := euler_block_pair_composite h63 (by norm_num)
  exact h64

theorem block_2 :
    eulerFiniteBlock eulerPrimeOneTerm 64 64 ≤ (10014734649/10000000000:ℝ) ∧
      eulerFiniteBlock eulerPrimeSqrtTerm 64 64 ≤ (10196948432/10000000000:ℝ) := by
  have h0 := euler_block_pair_zero 64
  have h1 := euler_block_pair_prime (r:=(11445523/1000000:ℝ))
    (A:=(10001174399/10000000000:ℝ)) (B:=(10013441602/10000000000:ℝ)) h0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := euler_block_pair_composite h1 (by norm_num)
  have h3 := euler_block_pair_composite h2 (by norm_num)
  have h4 := euler_block_pair_prime (r:=(11704699/1000000:ℝ))
    (A:=(10002247948/10000000000:ℝ)) (B:=(10026022575/10000000000:ℝ)) h3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := euler_block_pair_prime (r:=(11789826/1000000:ℝ))
    (A:=(10003290827/10000000000:ℝ)) (B:=(10038347157/10000000000:ℝ)) h4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h6 := euler_block_pair_composite h5 (by norm_num)
  have h7 := euler_block_pair_composite h6 (by norm_num)
  have h8 := euler_block_pair_composite h7 (by norm_num)
  have h9 := euler_block_pair_composite h8 (by norm_num)
  have h10 := euler_block_pair_prime (r:=(12206555/1000000:ℝ))
    (A:=(10004198073/10000000000:ℝ)) (B:=(10049460313/10000000000:ℝ)) h9
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h11 := euler_block_pair_prime (r:=(12288205/1000000:ℝ))
    (A:=(10005081446/10000000000:ℝ)) (B:=(10060364494/10000000000:ℝ)) h10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h12 := euler_block_pair_composite h11 (by norm_num)
  have h13 := euler_block_pair_composite h12 (by norm_num)
  have h14 := euler_block_pair_prime (r:=(12529964/1000000:ℝ))
    (A:=(10005898455/10000000000:ℝ)) (B:=(10070658142/10000000000:ℝ)) h13
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h15 := euler_block_pair_composite h14 (by norm_num)
  have h16 := euler_block_pair_composite h15 (by norm_num)
  have h17 := euler_block_pair_prime (r:=(12767145/1000000:ℝ))
    (A:=(10006656306/10000000000:ℝ)) (B:=(10080396350/10000000000:ℝ)) h16
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h18 := euler_block_pair_composite h17 (by norm_num)
  have h19 := euler_block_pair_prime (r:=(12922847/1000000:ℝ))
    (A:=(10007378235/10000000000:ℝ)) (B:=(10089794478/10000000000:ℝ)) h18
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h20 := euler_block_pair_composite h19 (by norm_num)
  have h21 := euler_block_pair_composite h20 (by norm_num)
  have h22 := euler_block_pair_prime (r:=(13152946/1000000:ℝ))
    (A:=(10008050865/10000000000:ℝ)) (B:=(10098714396/10000000000:ℝ)) h21
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h23 := euler_block_pair_composite h22 (by norm_num)
  have h24 := euler_block_pair_composite h23 (by norm_num)
  have h25 := euler_block_pair_prime (r:=(13379088/1000000:ℝ))
    (A:=(10008679078/10000000000:ℝ)) (B:=(10107195446/10000000000:ℝ)) h24
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h26 := euler_block_pair_prime (r:=(13453624/1000000:ℝ))
    (A:=(10009293485/10000000000:ℝ)) (B:=(10115542801/10000000000:ℝ)) h25
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h27 := euler_block_pair_composite h26 (by norm_num)
  have h28 := euler_block_pair_composite h27 (by norm_num)
  have h29 := euler_block_pair_composite h28 (by norm_num)
  have h30 := euler_block_pair_composite h29 (by norm_num)
  have h31 := euler_block_pair_prime (r:=(13820274/1000000:ℝ))
    (A:=(10009845114/10000000000:ℝ)) (B:=(10123247381/10000000000:ℝ)) h30
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h32 := euler_block_pair_prime (r:=(13892443/1000000:ℝ))
    (A:=(10010385370/10000000000:ℝ)) (B:=(10130837875/10000000000:ℝ)) h31
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h33 := euler_block_pair_composite h32 (by norm_num)
  have h34 := euler_block_pair_prime (r:=(14035668/1000000:ℝ))
    (A:=(10010903882/10000000000:ℝ)) (B:=(10138203104/10000000000:ℝ)) h33
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h35 := euler_block_pair_prime (r:=(14106735/1000000:ℝ))
    (A:=(10011412024/10000000000:ℝ)) (B:=(10145462480/10000000000:ℝ)) h34
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h36 := euler_block_pair_composite h35 (by norm_num)
  have h37 := euler_block_pair_composite h36 (by norm_num)
  have h38 := euler_block_pair_composite h37 (by norm_num)
  have h39 := euler_block_pair_composite h38 (by norm_num)
  have h40 := euler_block_pair_composite h39 (by norm_num)
  have h41 := euler_block_pair_prime (r:=(14525839/1000000:ℝ))
    (A:=(10011863905/10000000000:ℝ)) (B:=(10152114313/10000000000:ℝ)) h40
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h42 := euler_block_pair_composite h41 (by norm_num)
  have h43 := euler_block_pair_composite h42 (by norm_num)
  have h44 := euler_block_pair_composite h43 (by norm_num)
  have h45 := euler_block_pair_composite h44 (by norm_num)
  have h46 := euler_block_pair_composite h45 (by norm_num)
  have h47 := euler_block_pair_prime (r:=(14933184/1000000:ℝ))
    (A:=(10012268376/10000000000:ℝ)) (B:=(10158238961/10000000000:ℝ)) h46
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h48 := euler_block_pair_composite h47 (by norm_num)
  have h49 := euler_block_pair_prime (r:=(15066519/1000000:ℝ))
    (A:=(10012658703/10000000000:ℝ)) (B:=(10164205563/10000000000:ℝ)) h48
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h50 := euler_block_pair_prime (r:=(15132745/1000000:ℝ))
    (A:=(10013042242/10000000000:ℝ)) (B:=(10170097403/10000000000:ℝ)) h49
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h51 := euler_block_pair_composite h50 (by norm_num)
  have h52 := euler_block_pair_prime (r:=(15264337/1000000:ℝ))
    (A:=(10013412712/10000000000:ℝ)) (B:=(10175841070/10000000000:ℝ)) h51
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h53 := euler_block_pair_composite h52 (by norm_num)
  have h54 := euler_block_pair_composite h53 (by norm_num)
  have h55 := euler_block_pair_prime (r:=(15459624/1000000:ℝ))
    (A:=(10013764789/10000000000:ℝ)) (B:=(10181372335/10000000000:ℝ)) h54
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h56 := euler_block_pair_prime (r:=(15524174/1000000:ℝ))
    (A:=(10014111047/10000000000:ℝ)) (B:=(10186837668/10000000000:ℝ)) h55
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h57 := euler_block_pair_composite h56 (by norm_num)
  have h58 := euler_block_pair_composite h57 (by norm_num)
  have h59 := euler_block_pair_composite h58 (by norm_num)
  have h60 := euler_block_pair_composite h59 (by norm_num)
  have h61 := euler_block_pair_prime (r:=(15842979/1000000:ℝ))
    (A:=(10014430222/10000000000:ℝ)) (B:=(10191981569/10000000000:ℝ)) h60
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h62 := euler_block_pair_composite h61 (by norm_num)
  have h63 := euler_block_pair_composite h62 (by norm_num)
  have h64 := euler_block_pair_prime (r:=(16031219/1000000:ℝ))
    (A:=(10014734649/10000000000:ℝ)) (B:=(10196948432/10000000000:ℝ)) h63
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact h64

end Subcubic.EulerFinite

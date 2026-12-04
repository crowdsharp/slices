import Subcubic.Wheel210EulerSupport

/-! Generated exact Euler-product block certificates. -/
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.EulerFinite

theorem block_01 : eulerFiniteBlock wheelEulerTerm 0 64 ≤ (10317781005/10000000000 : ℝ) := by
  have h0 := wheelEuler_block_zero 0
  have h1 := wheelEuler_block_step (A := (10000000000/10000000000 : ℝ)) h0
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h2 := wheelEuler_block_step (A := (10000000000/10000000000 : ℝ)) h1
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h3 := wheelEuler_block_step (A := (10000000000/10000000000 : ℝ)) h2
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h4 := wheelEuler_block_step (A := (10000000000/10000000000 : ℝ)) h3
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h5 := wheelEuler_block_step (A := (10090909091/10000000000 : ℝ)) h4
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h6 := wheelEuler_block_step (A := (10155594406/10000000000 : ℝ)) h5
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h7 := wheelEuler_block_step (A := (10155594406/10000000000 : ℝ)) h6
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h8 := wheelEuler_block_step (A := (10192931151/10000000000 : ℝ)) h7
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h9 := wheelEuler_block_step (A := (10222735044/10000000000 : ℝ)) h8
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h10 := wheelEuler_block_step (A := (10222735044/10000000000 : ℝ)) h9
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h11 := wheelEuler_block_step (A := (10242938078/10000000000 : ℝ)) h10
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h12 := wheelEuler_block_step (A := (10242938078/10000000000 : ℝ)) h11
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h13 := wheelEuler_block_step (A := (10242938078/10000000000 : ℝ)) h12
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h14 := wheelEuler_block_step (A := (10255552534/10000000000 : ℝ)) h13
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h15 := wheelEuler_block_step (A := (10266580010/10000000000 : ℝ)) h14
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h16 := wheelEuler_block_step (A := (10266580010/10000000000 : ℝ)) h15
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h17 := wheelEuler_block_step (A := (10266580010/10000000000 : ℝ)) h16
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h18 := wheelEuler_block_step (A := (10274287653/10000000000 : ℝ)) h17
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h19 := wheelEuler_block_step (A := (10274287653/10000000000 : ℝ)) h18
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h20 := wheelEuler_block_step (A := (10280552463/10000000000 : ℝ)) h19
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h21 := wheelEuler_block_step (A := (10286244907/10000000000 : ℝ)) h20
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h22 := wheelEuler_block_step (A := (10286244907/10000000000 : ℝ)) h21
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h23 := wheelEuler_block_step (A := (10291002653/10000000000 : ℝ)) h22
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h24 := wheelEuler_block_step (A := (10291002653/10000000000 : ℝ)) h23
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h25 := wheelEuler_block_step (A := (10291002653/10000000000 : ℝ)) h24
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h26 := wheelEuler_block_step (A := (10294736689/10000000000 : ℝ)) h25
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h27 := wheelEuler_block_step (A := (10294736689/10000000000 : ℝ)) h26
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h28 := wheelEuler_block_step (A := (10294736689/10000000000 : ℝ)) h27
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h29 := wheelEuler_block_step (A := (10297745087/10000000000 : ℝ)) h28
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h30 := wheelEuler_block_step (A := (10300558679/10000000000 : ℝ)) h29
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h31 := wheelEuler_block_step (A := (10300558679/10000000000 : ℝ)) h30
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h32 := wheelEuler_block_step (A := (10300558679/10000000000 : ℝ)) h31
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h33 := wheelEuler_block_step (A := (10302888069/10000000000 : ℝ)) h32
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h34 := wheelEuler_block_step (A := (10302888069/10000000000 : ℝ)) h33
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h35 := wheelEuler_block_step (A := (10304961085/10000000000 : ℝ)) h34
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h36 := wheelEuler_block_step (A := (10306921695/10000000000 : ℝ)) h35
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h37 := wheelEuler_block_step (A := (10306921695/10000000000 : ℝ)) h36
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h38 := wheelEuler_block_step (A := (10306921695/10000000000 : ℝ)) h37
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h39 := wheelEuler_block_step (A := (10308594354/10000000000 : ℝ)) h38
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h40 := wheelEuler_block_step (A := (10308594354/10000000000 : ℝ)) h39
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h41 := wheelEuler_block_step (A := (10310108988/10000000000 : ℝ)) h40
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h42 := wheelEuler_block_step (A := (10310108988/10000000000 : ℝ)) h41
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h43 := wheelEuler_block_step (A := (10310108988/10000000000 : ℝ)) h42
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h44 := wheelEuler_block_step (A := (10311425397/10000000000 : ℝ)) h43
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h45 := wheelEuler_block_step (A := (10311425397/10000000000 : ℝ)) h44
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h46 := wheelEuler_block_step (A := (10311425397/10000000000 : ℝ)) h45
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h47 := wheelEuler_block_step (A := (10311425397/10000000000 : ℝ)) h46
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h48 := wheelEuler_block_step (A := (10312532724/10000000000 : ℝ)) h47
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h49 := wheelEuler_block_step (A := (10312532724/10000000000 : ℝ)) h48
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h50 := wheelEuler_block_step (A := (10313553767/10000000000 : ℝ)) h49
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h51 := wheelEuler_block_step (A := (10314535450/10000000000 : ℝ)) h50
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h52 := wheelEuler_block_step (A := (10314535450/10000000000 : ℝ)) h51
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h53 := wheelEuler_block_step (A := (10315444861/10000000000 : ℝ)) h52
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h54 := wheelEuler_block_step (A := (10316321131/10000000000 : ℝ)) h53
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h55 := wheelEuler_block_step (A := (10316321131/10000000000 : ℝ)) h54
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h56 := wheelEuler_block_step (A := (10317136264/10000000000 : ℝ)) h55
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h57 := wheelEuler_block_step (A := (10317136264/10000000000 : ℝ)) h56
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h58 := wheelEuler_block_step (A := (10317136264/10000000000 : ℝ)) h57
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h59 := wheelEuler_block_step (A := (10317136264/10000000000 : ℝ)) h58
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h60 := wheelEuler_block_step (A := (10317136264/10000000000 : ℝ)) h59
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h61 := wheelEuler_block_step (A := (10317136264/10000000000 : ℝ)) h60
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h62 := wheelEuler_block_step (A := (10317136264/10000000000 : ℝ)) h61
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h63 := wheelEuler_block_step (A := (10317781005/10000000000 : ℝ)) h62
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h64 := wheelEuler_block_step (A := (10317781005/10000000000 : ℝ)) h63
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  exact h64

theorem block_02 : eulerFiniteBlock wheelEulerTerm 64 64 ≤ (10007364750/10000000000 : ℝ) := by
  have h0 := wheelEuler_block_zero 64
  have h1 := wheelEuler_block_step (A := (10000587200/10000000000 : ℝ)) h0
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h2 := wheelEuler_block_step (A := (10000587200/10000000000 : ℝ)) h1
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h3 := wheelEuler_block_step (A := (10000587200/10000000000 : ℝ)) h2
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h4 := wheelEuler_block_step (A := (10001123943/10000000000 : ℝ)) h3
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h5 := wheelEuler_block_step (A := (10001645324/10000000000 : ℝ)) h4
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h6 := wheelEuler_block_step (A := (10001645324/10000000000 : ℝ)) h5
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h7 := wheelEuler_block_step (A := (10001645324/10000000000 : ℝ)) h6
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h8 := wheelEuler_block_step (A := (10001645324/10000000000 : ℝ)) h7
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h9 := wheelEuler_block_step (A := (10001645324/10000000000 : ℝ)) h8
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h10 := wheelEuler_block_step (A := (10002098873/10000000000 : ℝ)) h9
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h11 := wheelEuler_block_step (A := (10002540467/10000000000 : ℝ)) h10
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h12 := wheelEuler_block_step (A := (10002540467/10000000000 : ℝ)) h11
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h13 := wheelEuler_block_step (A := (10002540467/10000000000 : ℝ)) h12
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h14 := wheelEuler_block_step (A := (10002948868/10000000000 : ℝ)) h13
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h15 := wheelEuler_block_step (A := (10002948868/10000000000 : ℝ)) h14
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h16 := wheelEuler_block_step (A := (10002948868/10000000000 : ℝ)) h15
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h17 := wheelEuler_block_step (A := (10003327682/10000000000 : ℝ)) h16
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h18 := wheelEuler_block_step (A := (10003327682/10000000000 : ℝ)) h17
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h19 := wheelEuler_block_step (A := (10003688527/10000000000 : ℝ)) h18
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h20 := wheelEuler_block_step (A := (10003688527/10000000000 : ℝ)) h19
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h21 := wheelEuler_block_step (A := (10003688527/10000000000 : ℝ)) h20
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h22 := wheelEuler_block_step (A := (10004024718/10000000000 : ℝ)) h21
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h23 := wheelEuler_block_step (A := (10004024718/10000000000 : ℝ)) h22
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h24 := wheelEuler_block_step (A := (10004024718/10000000000 : ℝ)) h23
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h25 := wheelEuler_block_step (A := (10004338698/10000000000 : ℝ)) h24
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h26 := wheelEuler_block_step (A := (10004645768/10000000000 : ℝ)) h25
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h27 := wheelEuler_block_step (A := (10004645768/10000000000 : ℝ)) h26
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h28 := wheelEuler_block_step (A := (10004645768/10000000000 : ℝ)) h27
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h29 := wheelEuler_block_step (A := (10004645768/10000000000 : ℝ)) h28
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h30 := wheelEuler_block_step (A := (10004645768/10000000000 : ℝ)) h29
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h31 := wheelEuler_block_step (A := (10004921455/10000000000 : ℝ)) h30
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h32 := wheelEuler_block_step (A := (10005191450/10000000000 : ℝ)) h31
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h33 := wheelEuler_block_step (A := (10005191450/10000000000 : ℝ)) h32
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h34 := wheelEuler_block_step (A := (10005450572/10000000000 : ℝ)) h33
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h35 := wheelEuler_block_step (A := (10005704505/10000000000 : ℝ)) h34
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h36 := wheelEuler_block_step (A := (10005704505/10000000000 : ℝ)) h35
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h37 := wheelEuler_block_step (A := (10005704505/10000000000 : ℝ)) h36
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h38 := wheelEuler_block_step (A := (10005704505/10000000000 : ℝ)) h37
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h39 := wheelEuler_block_step (A := (10005704505/10000000000 : ℝ)) h38
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h40 := wheelEuler_block_step (A := (10005704505/10000000000 : ℝ)) h39
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h41 := wheelEuler_block_step (A := (10005930317/10000000000 : ℝ)) h40
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h42 := wheelEuler_block_step (A := (10005930317/10000000000 : ℝ)) h41
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h43 := wheelEuler_block_step (A := (10005930317/10000000000 : ℝ)) h42
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h44 := wheelEuler_block_step (A := (10005930317/10000000000 : ℝ)) h43
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h45 := wheelEuler_block_step (A := (10005930317/10000000000 : ℝ)) h44
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h46 := wheelEuler_block_step (A := (10005930317/10000000000 : ℝ)) h45
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h47 := wheelEuler_block_step (A := (10006132433/10000000000 : ℝ)) h46
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h48 := wheelEuler_block_step (A := (10006132433/10000000000 : ℝ)) h47
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h49 := wheelEuler_block_step (A := (10006327477/10000000000 : ℝ)) h48
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h50 := wheelEuler_block_step (A := (10006519126/10000000000 : ℝ)) h49
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h51 := wheelEuler_block_step (A := (10006519126/10000000000 : ℝ)) h50
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h52 := wheelEuler_block_step (A := (10006704240/10000000000 : ℝ)) h51
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h53 := wheelEuler_block_step (A := (10006704240/10000000000 : ℝ)) h52
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h54 := wheelEuler_block_step (A := (10006704240/10000000000 : ℝ)) h53
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h55 := wheelEuler_block_step (A := (10006880161/10000000000 : ℝ)) h54
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h56 := wheelEuler_block_step (A := (10007053171/10000000000 : ℝ)) h55
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h57 := wheelEuler_block_step (A := (10007053171/10000000000 : ℝ)) h56
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h58 := wheelEuler_block_step (A := (10007053171/10000000000 : ℝ)) h57
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h59 := wheelEuler_block_step (A := (10007053171/10000000000 : ℝ)) h58
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h60 := wheelEuler_block_step (A := (10007053171/10000000000 : ℝ)) h59
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h61 := wheelEuler_block_step (A := (10007212646/10000000000 : ℝ)) h60
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h62 := wheelEuler_block_step (A := (10007212646/10000000000 : ℝ)) h61
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h63 := wheelEuler_block_step (A := (10007212646/10000000000 : ℝ)) h62
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h64 := wheelEuler_block_step (A := (10007364750/10000000000 : ℝ)) h63
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  exact h64

end Subcubic.Wheel210.EulerFinite

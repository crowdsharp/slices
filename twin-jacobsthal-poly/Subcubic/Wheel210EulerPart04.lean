import Subcubic.Wheel210EulerPart03

/-! Generated exact Euler-product block certificates. -/
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.EulerFinite

theorem block_07 : eulerFiniteBlock wheelEulerTerm 384 64 ≤ (10000258166/10000000000 : ℝ) := by
  have h0 := wheelEuler_block_zero 384
  have h1 := wheelEuler_block_step (A := (10000000000/10000000000 : ℝ)) h0
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h2 := wheelEuler_block_step (A := (10000016758/10000000000 : ℝ)) h1
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h3 := wheelEuler_block_step (A := (10000016758/10000000000 : ℝ)) h2
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h4 := wheelEuler_block_step (A := (10000016758/10000000000 : ℝ)) h3
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h5 := wheelEuler_block_step (A := (10000016758/10000000000 : ℝ)) h4
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h6 := wheelEuler_block_step (A := (10000016758/10000000000 : ℝ)) h5
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h7 := wheelEuler_block_step (A := (10000016758/10000000000 : ℝ)) h6
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h8 := wheelEuler_block_step (A := (10000016758/10000000000 : ℝ)) h7
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h9 := wheelEuler_block_step (A := (10000032925/10000000000 : ℝ)) h8
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h10 := wheelEuler_block_step (A := (10000032925/10000000000 : ℝ)) h9
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h11 := wheelEuler_block_step (A := (10000032925/10000000000 : ℝ)) h10
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h12 := wheelEuler_block_step (A := (10000032925/10000000000 : ℝ)) h11
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h13 := wheelEuler_block_step (A := (10000032925/10000000000 : ℝ)) h12
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h14 := wheelEuler_block_step (A := (10000048688/10000000000 : ℝ)) h13
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h15 := wheelEuler_block_step (A := (10000048688/10000000000 : ℝ)) h14
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h16 := wheelEuler_block_step (A := (10000048688/10000000000 : ℝ)) h15
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h17 := wheelEuler_block_step (A := (10000048688/10000000000 : ℝ)) h16
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h18 := wheelEuler_block_step (A := (10000048688/10000000000 : ℝ)) h17
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h19 := wheelEuler_block_step (A := (10000048688/10000000000 : ℝ)) h18
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h20 := wheelEuler_block_step (A := (10000063987/10000000000 : ℝ)) h19
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h21 := wheelEuler_block_step (A := (10000079210/10000000000 : ℝ)) h20
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h22 := wheelEuler_block_step (A := (10000079210/10000000000 : ℝ)) h21
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h23 := wheelEuler_block_step (A := (10000079210/10000000000 : ℝ)) h22
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h24 := wheelEuler_block_step (A := (10000079210/10000000000 : ℝ)) h23
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h25 := wheelEuler_block_step (A := (10000079210/10000000000 : ℝ)) h24
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h26 := wheelEuler_block_step (A := (10000094065/10000000000 : ℝ)) h25
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h27 := wheelEuler_block_step (A := (10000108847/10000000000 : ℝ)) h26
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h28 := wheelEuler_block_step (A := (10000108847/10000000000 : ℝ)) h27
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h29 := wheelEuler_block_step (A := (10000123487/10000000000 : ℝ)) h28
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h30 := wheelEuler_block_step (A := (10000138056/10000000000 : ℝ)) h29
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h31 := wheelEuler_block_step (A := (10000138056/10000000000 : ℝ)) h30
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h32 := wheelEuler_block_step (A := (10000138056/10000000000 : ℝ)) h31
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h33 := wheelEuler_block_step (A := (10000138056/10000000000 : ℝ)) h32
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h34 := wheelEuler_block_step (A := (10000138056/10000000000 : ℝ)) h33
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h35 := wheelEuler_block_step (A := (10000152280/10000000000 : ℝ)) h34
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h36 := wheelEuler_block_step (A := (10000152280/10000000000 : ℝ)) h35
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h37 := wheelEuler_block_step (A := (10000152280/10000000000 : ℝ)) h36
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h38 := wheelEuler_block_step (A := (10000152280/10000000000 : ℝ)) h37
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h39 := wheelEuler_block_step (A := (10000152280/10000000000 : ℝ)) h38
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h40 := wheelEuler_block_step (A := (10000152280/10000000000 : ℝ)) h39
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h41 := wheelEuler_block_step (A := (10000152280/10000000000 : ℝ)) h40
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h42 := wheelEuler_block_step (A := (10000166040/10000000000 : ℝ)) h41
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h43 := wheelEuler_block_step (A := (10000166040/10000000000 : ℝ)) h42
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h44 := wheelEuler_block_step (A := (10000179672/10000000000 : ℝ)) h43
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h45 := wheelEuler_block_step (A := (10000193241/10000000000 : ℝ)) h44
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h46 := wheelEuler_block_step (A := (10000193241/10000000000 : ℝ)) h45
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h47 := wheelEuler_block_step (A := (10000206684/10000000000 : ℝ)) h46
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h48 := wheelEuler_block_step (A := (10000206684/10000000000 : ℝ)) h47
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h49 := wheelEuler_block_step (A := (10000206684/10000000000 : ℝ)) h48
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h50 := wheelEuler_block_step (A := (10000206684/10000000000 : ℝ)) h49
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h51 := wheelEuler_block_step (A := (10000206684/10000000000 : ℝ)) h50
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h52 := wheelEuler_block_step (A := (10000206684/10000000000 : ℝ)) h51
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h53 := wheelEuler_block_step (A := (10000206684/10000000000 : ℝ)) h52
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h54 := wheelEuler_block_step (A := (10000219701/10000000000 : ℝ)) h53
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h55 := wheelEuler_block_step (A := (10000219701/10000000000 : ℝ)) h54
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h56 := wheelEuler_block_step (A := (10000232600/10000000000 : ℝ)) h55
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h57 := wheelEuler_block_step (A := (10000245441/10000000000 : ℝ)) h56
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h58 := wheelEuler_block_step (A := (10000245441/10000000000 : ℝ)) h57
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h59 := wheelEuler_block_step (A := (10000258166/10000000000 : ℝ)) h58
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h60 := wheelEuler_block_step (A := (10000258166/10000000000 : ℝ)) h59
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h61 := wheelEuler_block_step (A := (10000258166/10000000000 : ℝ)) h60
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h62 := wheelEuler_block_step (A := (10000258166/10000000000 : ℝ)) h61
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h63 := wheelEuler_block_step (A := (10000258166/10000000000 : ℝ)) h62
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h64 := wheelEuler_block_step (A := (10000258166/10000000000 : ℝ)) h63
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  exact h64

theorem block_08 : eulerFiniteBlock wheelEulerTerm 448 64 ≤ (10000193850/10000000000 : ℝ) := by
  have h0 := wheelEuler_block_zero 448
  have h1 := wheelEuler_block_step (A := (10000000000/10000000000 : ℝ)) h0
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h2 := wheelEuler_block_step (A := (10000000000/10000000000 : ℝ)) h1
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h3 := wheelEuler_block_step (A := (10000000000/10000000000 : ℝ)) h2
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h4 := wheelEuler_block_step (A := (10000000000/10000000000 : ℝ)) h3
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h5 := wheelEuler_block_step (A := (10000012170/10000000000 : ℝ)) h4
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h6 := wheelEuler_block_step (A := (10000012170/10000000000 : ℝ)) h5
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h7 := wheelEuler_block_step (A := (10000024233/10000000000 : ℝ)) h6
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h8 := wheelEuler_block_step (A := (10000024233/10000000000 : ℝ)) h7
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h9 := wheelEuler_block_step (A := (10000024233/10000000000 : ℝ)) h8
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h10 := wheelEuler_block_step (A := (10000024233/10000000000 : ℝ)) h9
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h11 := wheelEuler_block_step (A := (10000036087/10000000000 : ℝ)) h10
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h12 := wheelEuler_block_step (A := (10000036087/10000000000 : ℝ)) h11
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h13 := wheelEuler_block_step (A := (10000036087/10000000000 : ℝ)) h12
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h14 := wheelEuler_block_step (A := (10000036087/10000000000 : ℝ)) h13
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h15 := wheelEuler_block_step (A := (10000036087/10000000000 : ℝ)) h14
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h16 := wheelEuler_block_step (A := (10000047687/10000000000 : ℝ)) h15
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h17 := wheelEuler_block_step (A := (10000047687/10000000000 : ℝ)) h16
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h18 := wheelEuler_block_step (A := (10000047687/10000000000 : ℝ)) h17
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h19 := wheelEuler_block_step (A := (10000047687/10000000000 : ℝ)) h18
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h20 := wheelEuler_block_step (A := (10000059090/10000000000 : ℝ)) h19
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h21 := wheelEuler_block_step (A := (10000059090/10000000000 : ℝ)) h20
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h22 := wheelEuler_block_step (A := (10000070396/10000000000 : ℝ)) h21
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h23 := wheelEuler_block_step (A := (10000070396/10000000000 : ℝ)) h22
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h24 := wheelEuler_block_step (A := (10000070396/10000000000 : ℝ)) h23
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h25 := wheelEuler_block_step (A := (10000081559/10000000000 : ℝ)) h24
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h26 := wheelEuler_block_step (A := (10000081559/10000000000 : ℝ)) h25
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h27 := wheelEuler_block_step (A := (10000081559/10000000000 : ℝ)) h26
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h28 := wheelEuler_block_step (A := (10000092582/10000000000 : ℝ)) h27
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h29 := wheelEuler_block_step (A := (10000092582/10000000000 : ℝ)) h28
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h30 := wheelEuler_block_step (A := (10000092582/10000000000 : ℝ)) h29
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h31 := wheelEuler_block_step (A := (10000092582/10000000000 : ℝ)) h30
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h32 := wheelEuler_block_step (A := (10000092582/10000000000 : ℝ)) h31
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h33 := wheelEuler_block_step (A := (10000092582/10000000000 : ℝ)) h32
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h34 := wheelEuler_block_step (A := (10000092582/10000000000 : ℝ)) h33
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h35 := wheelEuler_block_step (A := (10000103288/10000000000 : ℝ)) h34
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h36 := wheelEuler_block_step (A := (10000103288/10000000000 : ℝ)) h35
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h37 := wheelEuler_block_step (A := (10000113906/10000000000 : ℝ)) h36
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h38 := wheelEuler_block_step (A := (10000113906/10000000000 : ℝ)) h37
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h39 := wheelEuler_block_step (A := (10000113906/10000000000 : ℝ)) h38
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h40 := wheelEuler_block_step (A := (10000124394/10000000000 : ℝ)) h39
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h41 := wheelEuler_block_step (A := (10000124394/10000000000 : ℝ)) h40
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h42 := wheelEuler_block_step (A := (10000124394/10000000000 : ℝ)) h41
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h43 := wheelEuler_block_step (A := (10000134754/10000000000 : ℝ)) h42
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h44 := wheelEuler_block_step (A := (10000134754/10000000000 : ℝ)) h43
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h45 := wheelEuler_block_step (A := (10000134754/10000000000 : ℝ)) h44
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h46 := wheelEuler_block_step (A := (10000134754/10000000000 : ℝ)) h45
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h47 := wheelEuler_block_step (A := (10000144947/10000000000 : ℝ)) h46
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h48 := wheelEuler_block_step (A := (10000144947/10000000000 : ℝ)) h47
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h49 := wheelEuler_block_step (A := (10000144947/10000000000 : ℝ)) h48
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h50 := wheelEuler_block_step (A := (10000155018/10000000000 : ℝ)) h49
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h51 := wheelEuler_block_step (A := (10000155018/10000000000 : ℝ)) h50
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h52 := wheelEuler_block_step (A := (10000155018/10000000000 : ℝ)) h51
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h53 := wheelEuler_block_step (A := (10000155018/10000000000 : ℝ)) h52
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h54 := wheelEuler_block_step (A := (10000155018/10000000000 : ℝ)) h53
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h55 := wheelEuler_block_step (A := (10000155018/10000000000 : ℝ)) h54
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h56 := wheelEuler_block_step (A := (10000164851/10000000000 : ℝ)) h55
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h57 := wheelEuler_block_step (A := (10000164851/10000000000 : ℝ)) h56
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h58 := wheelEuler_block_step (A := (10000174606/10000000000 : ℝ)) h57
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h59 := wheelEuler_block_step (A := (10000174606/10000000000 : ℝ)) h58
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h60 := wheelEuler_block_step (A := (10000174606/10000000000 : ℝ)) h59
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h61 := wheelEuler_block_step (A := (10000184247/10000000000 : ℝ)) h60
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h62 := wheelEuler_block_step (A := (10000193850/10000000000 : ℝ)) h61
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h63 := wheelEuler_block_step (A := (10000193850/10000000000 : ℝ)) h62
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  have h64 := wheelEuler_block_step (A := (10000193850/10000000000 : ℝ)) h63
    (by norm_num [eulerOddPrimeFactor, wheelEulerTerm])
  exact h64

end Subcubic.Wheel210.EulerFinite

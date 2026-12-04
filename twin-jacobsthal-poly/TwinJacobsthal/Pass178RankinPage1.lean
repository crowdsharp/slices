import TwinJacobsthal.Pass178RankinCoverage

namespace TwinJacobsthal.Pass178
open Pass170
noncomputable section
set_option maxRecDepth 40000

def rankinBlocks1 : List (Array RankinBox) :=
  [
    rankinBoxes1Block0, rankinBoxes1Block1,
    rankinBoxes1Block2, rankinBoxes1Block3,
    rankinBoxes1Block4, rankinBoxes1Block5,
    rankinBoxes1Block6, rankinBoxes1Block7,
    rankinBoxes1Block8, rankinBoxes1Block9,
    rankinBoxes1Block10, rankinBoxes1Block11,
    rankinBoxes1Block12, rankinBoxes1Block13,
    rankinBoxes1Block14, rankinBoxes1Block15
  ]

theorem rankinCover1 : RankinCovered rankinBlocks1 835489899 1095854256 := by
  have h0 := cover_rankin_block rankinBoxes1Block0 (n := rankinBoxes1Block0.size - 1) (a:=835489899) (c:=852153217)
    rankin_part1_blk0 rankin_part1_contiguous0 (by decide +kernel) (by decide +kernel)
  have h1 := cover_rankin_block rankinBoxes1Block1 (n := rankinBoxes1Block1.size - 1) (a:=852153217) (c:=868816536)
    rankin_part1_blk1 rankin_part1_contiguous1 (by decide +kernel) (by decide +kernel)
  have h2 := cover_rankin_block rankinBoxes1Block2 (n := rankinBoxes1Block2.size - 1) (a:=868816536) (c:=885479855)
    rankin_part1_blk2 rankin_part1_contiguous2 (by decide +kernel) (by decide +kernel)
  have h3 := cover_rankin_block rankinBoxes1Block3 (n := rankinBoxes1Block3.size - 1) (a:=885479855) (c:=902143174)
    rankin_part1_blk3 rankin_part1_contiguous3 (by decide +kernel) (by decide +kernel)
  have h4 := cover_rankin_block rankinBoxes1Block4 (n := rankinBoxes1Block4.size - 1) (a:=902143174) (c:=918806493)
    rankin_part1_blk4 rankin_part1_contiguous4 (by decide +kernel) (by decide +kernel)
  have h5 := cover_rankin_block rankinBoxes1Block5 (n := rankinBoxes1Block5.size - 1) (a:=918806493) (c:=935469812)
    rankin_part1_blk5 rankin_part1_contiguous5 (by decide +kernel) (by decide +kernel)
  have h6 := cover_rankin_block rankinBoxes1Block6 (n := rankinBoxes1Block6.size - 1) (a:=935469812) (c:=952133131)
    rankin_part1_blk6 rankin_part1_contiguous6 (by decide +kernel) (by decide +kernel)
  have h7 := cover_rankin_block rankinBoxes1Block7 (n := rankinBoxes1Block7.size - 1) (a:=952133131) (c:=968796450)
    rankin_part1_blk7 rankin_part1_contiguous7 (by decide +kernel) (by decide +kernel)
  have h8 := cover_rankin_block rankinBoxes1Block8 (n := rankinBoxes1Block8.size - 1) (a:=968796450) (c:=985459769)
    rankin_part1_blk8 rankin_part1_contiguous8 (by decide +kernel) (by decide +kernel)
  have h9 := cover_rankin_block rankinBoxes1Block9 (n := rankinBoxes1Block9.size - 1) (a:=985459769) (c:=1002123088)
    rankin_part1_blk9 rankin_part1_contiguous9 (by decide +kernel) (by decide +kernel)
  have h10 := cover_rankin_block rankinBoxes1Block10 (n := rankinBoxes1Block10.size - 1) (a:=1002123088) (c:=1018786406)
    rankin_part1_blk10 rankin_part1_contiguous10 (by decide +kernel) (by decide +kernel)
  have h11 := cover_rankin_block rankinBoxes1Block11 (n := rankinBoxes1Block11.size - 1) (a:=1018786406) (c:=1035449725)
    rankin_part1_blk11 rankin_part1_contiguous11 (by decide +kernel) (by decide +kernel)
  have h12 := cover_rankin_block rankinBoxes1Block12 (n := rankinBoxes1Block12.size - 1) (a:=1035449725) (c:=1052113044)
    rankin_part1_blk12 rankin_part1_contiguous12 (by decide +kernel) (by decide +kernel)
  have h13 := cover_rankin_block rankinBoxes1Block13 (n := rankinBoxes1Block13.size - 1) (a:=1052113044) (c:=1068776363)
    rankin_part1_blk13 rankin_part1_contiguous13 (by decide +kernel) (by decide +kernel)
  have h14 := cover_rankin_block rankinBoxes1Block14 (n := rankinBoxes1Block14.size - 1) (a:=1068776363) (c:=1085439682)
    rankin_part1_blk14 rankin_part1_contiguous14 (by decide +kernel) (by decide +kernel)
  have h15 := cover_rankin_block rankinBoxes1Block15 (n := rankinBoxes1Block15.size - 1) (a:=1085439682) (c:=1095854256)
    rankin_part1_blk15 rankin_part1_contiguous15 (by decide +kernel) (by decide +kernel)
  have q0 := (h0.append h1).append (h2.append h3)
  have q1 := (h4.append h5).append (h6.append h7)
  have q2 := (h8.append h9).append (h10.append h11)
  have q3 := (h12.append h13).append (h14.append h15)
  exact (q0.append q1).append (q2.append q3)

end
end TwinJacobsthal.Pass178

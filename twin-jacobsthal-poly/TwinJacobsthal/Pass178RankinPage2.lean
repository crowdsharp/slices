import TwinJacobsthal.Pass178RankinCoverage

namespace TwinJacobsthal.Pass178
open Pass170
noncomputable section
set_option maxRecDepth 40000

def rankinBlocks2 : List (Array RankinBox) :=
  [
    rankinBoxes2Block0, rankinBoxes2Block1,
    rankinBoxes2Block2, rankinBoxes2Block3,
    rankinBoxes2Block4, rankinBoxes2Block5,
    rankinBoxes2Block6, rankinBoxes2Block7,
    rankinBoxes2Block8, rankinBoxes2Block9,
    rankinBoxes2Block10, rankinBoxes2Block11,
    rankinBoxes2Block12, rankinBoxes2Block13,
    rankinBoxes2Block14, rankinBoxes2Block15
  ]

theorem rankinCover2 : RankinCovered rankinBlocks2 1095854256 2996245306 := by
  have h0 := cover_rankin_block rankinBoxes2Block0 (n := rankinBoxes2Block0.size - 1) (a:=1095854256) (c:=1112517575)
    rankin_part2_blk0 rankin_part2_contiguous0 (by decide +kernel) (by decide +kernel)
  have h1 := cover_rankin_block rankinBoxes2Block1 (n := rankinBoxes2Block1.size - 1) (a:=1112517575) (c:=1129180894)
    rankin_part2_blk1 rankin_part2_contiguous1 (by decide +kernel) (by decide +kernel)
  have h2 := cover_rankin_block rankinBoxes2Block2 (n := rankinBoxes2Block2.size - 1) (a:=1129180894) (c:=1145844213)
    rankin_part2_blk2 rankin_part2_contiguous2 (by decide +kernel) (by decide +kernel)
  have h3 := cover_rankin_block rankinBoxes2Block3 (n := rankinBoxes2Block3.size - 1) (a:=1145844213) (c:=1162507532)
    rankin_part2_blk3 rankin_part2_contiguous3 (by decide +kernel) (by decide +kernel)
  have h4 := cover_rankin_block rankinBoxes2Block4 (n := rankinBoxes2Block4.size - 1) (a:=1162507532) (c:=1179170851)
    rankin_part2_blk4 rankin_part2_contiguous4 (by decide +kernel) (by decide +kernel)
  have h5 := cover_rankin_block rankinBoxes2Block5 (n := rankinBoxes2Block5.size - 1) (a:=1179170851) (c:=1195834170)
    rankin_part2_blk5 rankin_part2_contiguous5 (by decide +kernel) (by decide +kernel)
  have h6 := cover_rankin_block rankinBoxes2Block6 (n := rankinBoxes2Block6.size - 1) (a:=1195834170) (c:=1344180225)
    rankin_part2_blk6 rankin_part2_contiguous6 (by decide +kernel) (by decide +kernel)
  have h7 := cover_rankin_block rankinBoxes2Block7 (n := rankinBoxes2Block7.size - 1) (a:=1344180225) (c:=1536420525)
    rankin_part2_blk7 rankin_part2_contiguous7 (by decide +kernel) (by decide +kernel)
  have h8 := cover_rankin_block rankinBoxes2Block8 (n := rankinBoxes2Block8.size - 1) (a:=1536420525) (c:=1728660826)
    rankin_part2_blk8 rankin_part2_contiguous8 (by decide +kernel) (by decide +kernel)
  have h9 := cover_rankin_block rankinBoxes2Block9 (n := rankinBoxes2Block9.size - 1) (a:=1728660826) (c:=1920901126)
    rankin_part2_blk9 rankin_part2_contiguous9 (by decide +kernel) (by decide +kernel)
  have h10 := cover_rankin_block rankinBoxes2Block10 (n := rankinBoxes2Block10.size - 1) (a:=1920901126) (c:=2113141426)
    rankin_part2_blk10 rankin_part2_contiguous10 (by decide +kernel) (by decide +kernel)
  have h11 := cover_rankin_block rankinBoxes2Block11 (n := rankinBoxes2Block11.size - 1) (a:=2113141426) (c:=2305381727)
    rankin_part2_blk11 rankin_part2_contiguous11 (by decide +kernel) (by decide +kernel)
  have h12 := cover_rankin_block rankinBoxes2Block12 (n := rankinBoxes2Block12.size - 1) (a:=2305381727) (c:=2497622027)
    rankin_part2_blk12 rankin_part2_contiguous12 (by decide +kernel) (by decide +kernel)
  have h13 := cover_rankin_block rankinBoxes2Block13 (n := rankinBoxes2Block13.size - 1) (a:=2497622027) (c:=2689862327)
    rankin_part2_blk13 rankin_part2_contiguous13 (by decide +kernel) (by decide +kernel)
  have h14 := cover_rankin_block rankinBoxes2Block14 (n := rankinBoxes2Block14.size - 1) (a:=2689862327) (c:=2882102628)
    rankin_part2_blk14 rankin_part2_contiguous14 (by decide +kernel) (by decide +kernel)
  have h15 := cover_rankin_block rankinBoxes2Block15 (n := rankinBoxes2Block15.size - 1) (a:=2882102628) (c:=2996245306)
    rankin_part2_blk15 rankin_part2_contiguous15 (by decide +kernel) (by decide +kernel)
  have q0 := (h0.append h1).append (h2.append h3)
  have q1 := (h4.append h5).append (h6.append h7)
  have q2 := (h8.append h9).append (h10.append h11)
  have q3 := (h12.append h13).append (h14.append h15)
  exact (q0.append q1).append (q2.append q3)

end
end TwinJacobsthal.Pass178

import TwinJacobsthal.Pass178RankinCoverage

namespace TwinJacobsthal.Pass178
open Pass170
noncomputable section
set_option maxRecDepth 40000

def rankinBlocks0 : List (Array RankinBox) :=
  [
    rankinBoxes0Block0, rankinBoxes0Block1,
    rankinBoxes0Block2, rankinBoxes0Block3,
    rankinBoxes0Block4, rankinBoxes0Block5,
    rankinBoxes0Block6, rankinBoxes0Block7,
    rankinBoxes0Block8, rankinBoxes0Block9,
    rankinBoxes0Block10, rankinBoxes0Block11,
    rankinBoxes0Block12, rankinBoxes0Block13,
    rankinBoxes0Block14, rankinBoxes0Block15
  ]

theorem rankinCover0 : RankinCovered rankinBlocks0 575646270 835489899 := by
  have h0 := cover_rankin_block rankinBoxes0Block0 (n := rankinBoxes0Block0.size - 1) (a:=575646270) (c:=592309588)
    rankin_part0_blk0 rankin_part0_contiguous0 (by decide +kernel) (by decide +kernel)
  have h1 := cover_rankin_block rankinBoxes0Block1 (n := rankinBoxes0Block1.size - 1) (a:=592309588) (c:=608972907)
    rankin_part0_blk1 rankin_part0_contiguous1 (by decide +kernel) (by decide +kernel)
  have h2 := cover_rankin_block rankinBoxes0Block2 (n := rankinBoxes0Block2.size - 1) (a:=608972907) (c:=625636226)
    rankin_part0_blk2 rankin_part0_contiguous2 (by decide +kernel) (by decide +kernel)
  have h3 := cover_rankin_block rankinBoxes0Block3 (n := rankinBoxes0Block3.size - 1) (a:=625636226) (c:=642299545)
    rankin_part0_blk3 rankin_part0_contiguous3 (by decide +kernel) (by decide +kernel)
  have h4 := cover_rankin_block rankinBoxes0Block4 (n := rankinBoxes0Block4.size - 1) (a:=642299545) (c:=658962864)
    rankin_part0_blk4 rankin_part0_contiguous4 (by decide +kernel) (by decide +kernel)
  have h5 := cover_rankin_block rankinBoxes0Block5 (n := rankinBoxes0Block5.size - 1) (a:=658962864) (c:=675626183)
    rankin_part0_blk5 rankin_part0_contiguous5 (by decide +kernel) (by decide +kernel)
  have h6 := cover_rankin_block rankinBoxes0Block6 (n := rankinBoxes0Block6.size - 1) (a:=675626183) (c:=692289502)
    rankin_part0_blk6 rankin_part0_contiguous6 (by decide +kernel) (by decide +kernel)
  have h7 := cover_rankin_block rankinBoxes0Block7 (n := rankinBoxes0Block7.size - 1) (a:=692289502) (c:=708952821)
    rankin_part0_blk7 rankin_part0_contiguous7 (by decide +kernel) (by decide +kernel)
  have h8 := cover_rankin_block rankinBoxes0Block8 (n := rankinBoxes0Block8.size - 1) (a:=708952821) (c:=725616140)
    rankin_part0_blk8 rankin_part0_contiguous8 (by decide +kernel) (by decide +kernel)
  have h9 := cover_rankin_block rankinBoxes0Block9 (n := rankinBoxes0Block9.size - 1) (a:=725616140) (c:=742279458)
    rankin_part0_blk9 rankin_part0_contiguous9 (by decide +kernel) (by decide +kernel)
  have h10 := cover_rankin_block rankinBoxes0Block10 (n := rankinBoxes0Block10.size - 1) (a:=742279458) (c:=758942777)
    rankin_part0_blk10 rankin_part0_contiguous10 (by decide +kernel) (by decide +kernel)
  have h11 := cover_rankin_block rankinBoxes0Block11 (n := rankinBoxes0Block11.size - 1) (a:=758942777) (c:=775606096)
    rankin_part0_blk11 rankin_part0_contiguous11 (by decide +kernel) (by decide +kernel)
  have h12 := cover_rankin_block rankinBoxes0Block12 (n := rankinBoxes0Block12.size - 1) (a:=775606096) (c:=792269415)
    rankin_part0_blk12 rankin_part0_contiguous12 (by decide +kernel) (by decide +kernel)
  have h13 := cover_rankin_block rankinBoxes0Block13 (n := rankinBoxes0Block13.size - 1) (a:=792269415) (c:=808932734)
    rankin_part0_blk13 rankin_part0_contiguous13 (by decide +kernel) (by decide +kernel)
  have h14 := cover_rankin_block rankinBoxes0Block14 (n := rankinBoxes0Block14.size - 1) (a:=808932734) (c:=825596053)
    rankin_part0_blk14 rankin_part0_contiguous14 (by decide +kernel) (by decide +kernel)
  have h15 := cover_rankin_block rankinBoxes0Block15 (n := rankinBoxes0Block15.size - 1) (a:=825596053) (c:=835489899)
    rankin_part0_blk15 rankin_part0_contiguous15 (by decide +kernel) (by decide +kernel)
  have q0 := (h0.append h1).append (h2.append h3)
  have q1 := (h4.append h5).append (h6.append h7)
  have q2 := (h8.append h9).append (h10.append h11)
  have q3 := (h12.append h13).append (h14.append h15)
  exact (q0.append q1).append (q2.append q3)

end
end TwinJacobsthal.Pass178

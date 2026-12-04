import TwinJacobsthal.Pass178RankinCoverage

namespace TwinJacobsthal.Pass178
open Pass170
noncomputable section
set_option maxRecDepth 40000

def rankinBlocks3 : List (Array RankinBox) :=
  [
    rankinBoxes3Block0, rankinBoxes3Block1,
    rankinBoxes3Block2, rankinBoxes3Block3,
    rankinBoxes3Block4, rankinBoxes3Block5,
    rankinBoxes3Block6, rankinBoxes3Block7,
    rankinBoxes3Block8, rankinBoxes3Block9,
    rankinBoxes3Block10, rankinBoxes3Block11,
    rankinBoxes3Block12, rankinBoxes3Block13,
    rankinBoxes3Block14, rankinBoxes3Block15
  ]

theorem rankinCover3 : RankinCovered rankinBlocks3 2996245306 6000000000 := by
  have h0 := cover_rankin_block rankinBoxes3Block0 (n := rankinBoxes3Block0.size - 1) (a:=2996245306) (c:=3188485607)
    rankin_part3_blk0 rankin_part3_contiguous0 (by decide +kernel) (by decide +kernel)
  have h1 := cover_rankin_block rankinBoxes3Block1 (n := rankinBoxes3Block1.size - 1) (a:=3188485607) (c:=3380725907)
    rankin_part3_blk1 rankin_part3_contiguous1 (by decide +kernel) (by decide +kernel)
  have h2 := cover_rankin_block rankinBoxes3Block2 (n := rankinBoxes3Block2.size - 1) (a:=3380725907) (c:=3572966207)
    rankin_part3_blk2 rankin_part3_contiguous2 (by decide +kernel) (by decide +kernel)
  have h3 := cover_rankin_block rankinBoxes3Block3 (n := rankinBoxes3Block3.size - 1) (a:=3572966207) (c:=3765206508)
    rankin_part3_blk3 rankin_part3_contiguous3 (by decide +kernel) (by decide +kernel)
  have h4 := cover_rankin_block rankinBoxes3Block4 (n := rankinBoxes3Block4.size - 1) (a:=3765206508) (c:=3957446808)
    rankin_part3_blk4 rankin_part3_contiguous4 (by decide +kernel) (by decide +kernel)
  have h5 := cover_rankin_block rankinBoxes3Block5 (n := rankinBoxes3Block5.size - 1) (a:=3957446808) (c:=4149687108)
    rankin_part3_blk5 rankin_part3_contiguous5 (by decide +kernel) (by decide +kernel)
  have h6 := cover_rankin_block rankinBoxes3Block6 (n := rankinBoxes3Block6.size - 1) (a:=4149687108) (c:=4341927409)
    rankin_part3_blk6 rankin_part3_contiguous6 (by decide +kernel) (by decide +kernel)
  have h7 := cover_rankin_block rankinBoxes3Block7 (n := rankinBoxes3Block7.size - 1) (a:=4341927409) (c:=4534167709)
    rankin_part3_blk7 rankin_part3_contiguous7 (by decide +kernel) (by decide +kernel)
  have h8 := cover_rankin_block rankinBoxes3Block8 (n := rankinBoxes3Block8.size - 1) (a:=4534167709) (c:=4726408010)
    rankin_part3_blk8 rankin_part3_contiguous8 (by decide +kernel) (by decide +kernel)
  have h9 := cover_rankin_block rankinBoxes3Block9 (n := rankinBoxes3Block9.size - 1) (a:=4726408010) (c:=4918648310)
    rankin_part3_blk9 rankin_part3_contiguous9 (by decide +kernel) (by decide +kernel)
  have h10 := cover_rankin_block rankinBoxes3Block10 (n := rankinBoxes3Block10.size - 1) (a:=4918648310) (c:=5110888610)
    rankin_part3_blk10 rankin_part3_contiguous10 (by decide +kernel) (by decide +kernel)
  have h11 := cover_rankin_block rankinBoxes3Block11 (n := rankinBoxes3Block11.size - 1) (a:=5110888610) (c:=5303128911)
    rankin_part3_blk11 rankin_part3_contiguous11 (by decide +kernel) (by decide +kernel)
  have h12 := cover_rankin_block rankinBoxes3Block12 (n := rankinBoxes3Block12.size - 1) (a:=5303128911) (c:=5495369211)
    rankin_part3_blk12 rankin_part3_contiguous12 (by decide +kernel) (by decide +kernel)
  have h13 := cover_rankin_block rankinBoxes3Block13 (n := rankinBoxes3Block13.size - 1) (a:=5495369211) (c:=5687609511)
    rankin_part3_blk13 rankin_part3_contiguous13 (by decide +kernel) (by decide +kernel)
  have h14 := cover_rankin_block rankinBoxes3Block14 (n := rankinBoxes3Block14.size - 1) (a:=5687609511) (c:=5879849812)
    rankin_part3_blk14 rankin_part3_contiguous14 (by decide +kernel) (by decide +kernel)
  have h15 := cover_rankin_block rankinBoxes3Block15 (n := rankinBoxes3Block15.size - 1) (a:=5879849812) (c:=6000000000)
    rankin_part3_blk15 rankin_part3_contiguous15 (by decide +kernel) (by decide +kernel)
  have q0 := (h0.append h1).append (h2.append h3)
  have q1 := (h4.append h5).append (h6.append h7)
  have q2 := (h8.append h9).append (h10.append h11)
  have q3 := (h12.append h13).append (h14.append h15)
  exact (q0.append q1).append (q2.append q3)

end
end TwinJacobsthal.Pass178

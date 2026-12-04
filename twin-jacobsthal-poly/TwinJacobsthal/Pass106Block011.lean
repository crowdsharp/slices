import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment357593 : Bracket 357593 (15267928765,15267954440) → Bracket 358617 (15260767360,15260793110) := by
  have hm : (compositeMask 357593 1024 divisors)%2^1024 = 0xefbeefbfffebffffffeffbfffffffbffbbffbffbffbeffebfeffffffffffefffffeffffbbffeffeefaffaefffffffbffefbbeffeffffefffffaeffffffffffefbfffffbeeffffbffffbfffffffefefbeffbffffffffffffefffffffbfffffbffffbfefbefefffefbebffbffffffaefbfffffbffefbefbbebeefffffffbebfffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment358617 : Bracket 358617 (15260767360,15260793110) → Bracket 359641 (15253459863,15253485680) := by
  have hm : (compositeMask 358617 1024 divisors)%2^1024 = 0xfeffefffffbffbeffffaffeffbffffffefeffffbaffffffefefffffaffbfffeffeffffeeffffffbbffbffafbffbffbbffffbffbffffebffffffffbbffefbbefeffffbfefffffffefbffffefffbfefffbbefbfbefffffbffffbffffebafffffaffbebffbfffeffffbfffeffbffefffefbffefbbffbfbefbfeffebffffffefffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment359641 : Bracket 359641 (15253459863,15253485680) → Bracket 360181 (15250832332,15250858175) := by
  have hm : (compositeMask 359641 540 divisors)%2^540 = 0xffebbfffffffffffffffffaffffbfffeeffefffbfffbffffbeffffffffffffeffffbffeffffffeffffbffefffffffffffffbfffbefefbfffbffbeffefffffffffbefffe := by decide +kernel
  apply segment_sound_trim (width:=540) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment360181 : Bracket 360181 (15250832332,15250858175) → Bracket 360182 (15250747647,15250773491) := by
  have hm : (compositeMask 360181 1 divisors)%2^1 = 0x0 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment360182 : Bracket 360182 (15250747647,15250773491) → Bracket 361206 (15245167018,15245192918) := by
  have hm : (compositeMask 360182 1024 divisors)%2^1024 = 0xfffffdfffffdfffffffffffdffff5fffff7ffffffff7ffff7fd7ff7fd77ffdf75fffffffffdf7fffffff7dff5fffffdd77ffdfffff5ff7ffff7fffffffffffffffffffffff77ff7fffffdffff77ffffffffdff7ffffffd7ff7ffffffff77fffdffff7ffdfffdfffffffffffff7ffdf7fdfff75ff7dfff7fffff77dffffff77df := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment361206 : Bracket 361206 (15245167018,15245192918) → Bracket 362230 (15237750644,15237776619) := by
  have hm : (compositeMask 361206 1024 divisors)%2^1024 = 0xff7f7fdffdfff7fff7ffddf7ffffffdfdf7ff7ff7fdf5fffffdfffffdff7ffdf7df7fffdfffdfdff7d7fffff75ffffffdffffffffdfdf75ffff7dfffdffffddffffffffdfdfffdffd7df7ffffffffffffff7fff7ff7f7fdfdffddfdffff7ff7dffddf7f7ff7fd7ffffffff7fdf7d7ff7fdf7f7fffffffdfdfffffff77ffdd75f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment362230 : Bracket 362230 (15237750644,15237776619) → Bracket 363254 (15231450494,15231476531) := by
  have hm : (compositeMask 362230 1024 divisors)%2^1024 = 0xfffffffff7dffdffffdf7ff77d7ffffffdffffffffffffdf5ffddf7fffd7ffffffddf7f7fff5ff7ffdfffdfdf7ffffffddffdffffffffffff7fffffffffdf77d7fffdf7fdfff7ffffffff7fffff77ffffffdffff7ff7f7fffffffff7fffffffffff7ffdff7dffd7fdffdfff7ff77dfdf77dfdf7fffff7dff5ff7ffffffffff77 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment363254 : Bracket 363254 (15231450494,15231476531) → Bracket 364278 (15224416925,15224443032) := by
  have hm : (compositeMask 363254 1024 divisors)%2^1024 = 0xfddffffff7fffdff7ffff7ddffdfffffff7ff5fffffdfffffdf77ffffffffddfffffffff7ff7fdfdff5f7fffff7dff7ff5fffdfffffff7f77ffff7fdffffff7df77dffffdffdffffffdfdf7fffdfffffffffdfdfffff7f77f7df7dff7f77dffffff7dff7fffdfffffd7dffffffd77fffdf5df5fffdfff7ff77ffffffff7d7ff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment364278 : Bracket 364278 (15224416925,15224443032) → Bracket 365302 (15217490286,15217516465) := by
  have hm : (compositeMask 364278 1024 divisors)%2^1024 = 0xf75ffffffff7d7fffdffff7ff7ffffdf7ffdffdff7f7fdffdffff7ffff7dfffffdffff77ffdf77ffdffff7fffdf7fff5ff7fffdfddf7ffff7fffff7ffffff7fffffffffdf5dfdfffff7fffdfddffff7ff7ffdfffdf7ffdf7fffdffdffffffd77ffdff7ffdffffffdffdfddfff7fdf7dffff7ffdf7fffff7ff77ff7f7fdffd7ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment365302 : Bracket 365302 (15217490286,15217516465) → Bracket 366326 (15210503301,15210529551) := by
  have hm : (compositeMask 365302 1024 divisors)%2^1024 = 0xfff7dfff7dff7f7fdffffdffdf77dffdf7ff7f75f7ffffdf7dfffffdf7ffff7fffff7ffffd7fdf7ff7fffdfff7ffffff7f77fffffdffffffffffffdffd7ffffff7ff7dffdf7ffdff5fffffffffffdff7dfff7ffffff5ffdfffdffffddffff5ff7ffff7ddfff75ffff7fdf5df7ffff7fffddf5ffffffff7f7ff7fffff7dfffffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment366326 : Bracket 366326 (15210503301,15210529551) → Bracket 367350 (15203539108,15203565427) := by
  have hm : (compositeMask 366326 1024 divisors)%2^1024 = 0xfffffff7f75fffffff77ff5fffdffd7fdffdf7ff7f7fffdfffffdffdd7fffff7ffffff7ffff7fff7df5ffdf77ffdff7dfff7ff7fffdf7fdf7ff7f7ff7fdf5ff7ff7fffdffffddfffffffffffff7df7f7fd77ffdf7ffffffffffdfffffdfdf7ffffffffffdffffff77dfff7fffdffdd7ffffd77ffdff7ff7ffdffffffffdd7ff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment367350 : Bracket 367350 (15203539108,15203565427) → Bracket 368374 (15196927924,15196954308) := by
  have hm : (compositeMask 367350 1024 divisors)%2^1024 = 0xf7ddfffffffddfffffff7dfdf7ffffffdff5dfffffff7f7fffdffff77f7ff7ff7ddfdff7df7fffdffdffff7f7fffffffffffffff7f7fffffffff7ffff7ddffdfff77f7fdfddfffffff7f77dffffdffdf7ff7fdffdffdfff7fdffd7ff7fff7f7fdf7fffff7ff5ffdf7fdffdffff7fffffff7ff77fffffdfffffff7dfffff7ff7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment368374 : Bracket 368374 (15196927924,15196954308) → Bracket 369398 (15191161384,15191187830) := by
  have hm : (compositeMask 368374 1024 divisors)%2^1024 = 0xfffffffff7f7ffffdffdffff7f7fdfff7dff7dffffffffdfff7dff7ff7fffffdf77ffdfffff7fffd7ddfffffffff7dff7dffffffffffff7fdfdffffffdffdffff7f7fff7fffff7ffffffd7fd7dff7ffffffdf7f7ff7ffffff7ffffffff5dfff7fffff7ff77ffdffffffdffdfdff7f7dfffdffffdffff7ddfffffffdffdffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment369398 : Bracket 369398 (15191161384,15191187830) → Bracket 370422 (15185659523,15185686027) := by
  have hm : (compositeMask 369398 1024 divisors)%2^1024 = 0x7fdffdffdfff7fffffffffffffffffffffffffff7ffdf7fffff77dfdf7fffff7fdffdfff7ff7fffdffdff7ffdf77fffff7ff7ff7df7dfddffff5ffdfffffff77ffff7fff7fffffdff7f75f7ffffff5fffffffffdffdfdfffff7dfffffff7ff5ffdff7fffffffffffff7fffff77ffdfffffffffffddffff7fffffffffffdff5ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment370422 : Bracket 370422 (15185659523,15185686027) → Bracket 371446 (15179192277,15179218847) := by
  have hm : (compositeMask 370422 1024 divisors)%2^1024 = 0xfffffff7ffffff5dfffffdf7ff5f7ff7fdfddfdff7fffff7d7ff77dfff7ffffdffd7fffff7fd7fdfffffffdffddffd7ff7ffffff5fffffffffffffffffff7ffffffdfffff7dfddf5ffffffff7fffff7ff7f7fffffffdffffffffdfffffff7dfdf7fd7ffffffdffdf77df7fffffdff7ffdff7f7fffdffff7fdf7dfdffdff5ffdd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment371446 : Bracket 371446 (15179192277,15179218847) → Bracket 372470 (15172990937,15173017566) := by
  have hm : (compositeMask 371446 1024 divisors)%2^1024 = 0xff7fdfdfffffff77f77ffff7ddfff7fffffffff5ffdf77ff7d7dfffff7fffdffffffffffdf7dffff7ff7dff7ffdfffffffffdf5ff7ff7ffdff7ffdffff7fdfff7dff5ff5fffffff7fffff77ff7dfdf7dffffffff7fffdffffffffff7fffdffffdfffffff7dfffffdf7dff7ffffffdfff7ff7ff7ffffffff77fffdffdfdffff7d := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106

import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment784437 : Bracket 784437 (13554071396,13554124791) → Bracket 785461 (13551343402,13551396865) := by
  have hm : (compositeMask 784437 1024 divisors)%2^1024 = 0xbffffffbfbfeffffffffefffbeefbefeefeffbfbbefbfffeffffefffffbebffbbffffffffbfbeffbffefbbffbefefffffffffeffffefffefffbffffeffffeeffffbffffbefffefffffffbfbfffeefbfffffffbfeffffffffeffffffbbeffffeffbfffffeffefffffbfffffbffffbeeffefffbaffffffeffeffefeffbfbefbbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment785461 : Bracket 785461 (13551343402,13551396865) → Bracket 786485 (13548860756,13548914283) := by
  have hm : (compositeMask 785461 1024 divisors)%2^1024 = 0xfffeffffefffebffbffbffffffffbffffeffefeffbfbbffffffffbffffbfeffffbffbffeffffbefbfffbfffffbfffefffffffefffebefbfffbffeeffefffffffffbffbbfffffaffffbfffffbfffeeffffbffffffefafffffaeffffefffefbffefffffefffffbffffbfefffbbfffffefbffbeeffffeffeffbfffffaffffbffffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment786485 : Bracket 786485 (13548860756,13548914283) → Bracket 787509 (13546416314,13546469905) := by
  have hm : (compositeMask 786485 1024 divisors)%2^1024 = 0xffffefbefefffffbfbeebfffffffffffffffeeffffeebffffeffffeffefffeffffbfffffeffbffffbeffffffefffbfffbfffffbfbffbfebfefbfbffffefffffffffbbfbffbfefeefbffffffeffebefffffbfffffeefbffffbfffffffffbfffffbffffbffbaefbfffeffebffffffefffefffffebfffffffebbfffffffffffffbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment787509 : Bracket 787509 (13546416314,13546469905) → Bracket 788533 (13543528624,13543582286) := by
  have hm : (compositeMask 787509 1024 divisors)%2^1024 = 0xbbefffffeffffbffbfffeffffeffbefffbefbbefefbeebffffffeefefffffbffffbefffffffbfffeeffffefffefbfbefffffefffffbffeebfefbffffffefefbbffeffbeffefeffffffffbfffffffbbffffbbfffffffffefffbefbbffeffbefaffefbbffffffffbffefffffffbfffeffbfffeffefeffffffeffffffbeefeffaef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment788533 : Bracket 788533 (13543528624,13543582286) → Bracket 789189 (13541811910,13541865616) := by
  have hm : (compositeMask 788533 656 divisors)%2^656 = 0xfeffeffffeffeeffeffefeefbffeffbffffffffaffefffebefffffbffbffbefefbfffffbefbfffeebbffefffffffbefffffeffbfffeffffffffffbfffefffbfeffffbfbffffffeffffbfffffffefaffeffef := by decide +kernel
  apply segment_sound_trim (width:=656) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment789189 : Bracket 789189 (13541811910,13541865616) → Bracket 789190 (13541811910,13541865616) := by
  have hm : (compositeMask 789189 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment789190 : Bracket 789190 (13541811910,13541865616) → Bracket 790214 (13539480028,13539533794) := by
  have hm : (compositeMask 789190 1024 divisors)%2^1024 = 0xfff5ff7fffd7fffffffffff7ffffdf7dfffffdf7dfdff7ff7fffdfffffd7fdf5ffff7fffffffffffffdffffff7ddffff7dfffffff7ffffffffff7fdfdff7f77ffff7dff5ffff7ffffdfdffdfffff5ff7dfff7fffff7dfffdffff5ffff7ffffffdfffffdffdfffd7ff7fdfffffdffdfdffdffffffffffffffdfffffdf7fffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment790214 : Bracket 790214 (13539480028,13539533794) → Bracket 791238 (13536740597,13536794431) := by
  have hm : (compositeMask 790214 1024 divisors)%2^1024 = 0xf7dffff7f7fdfffffffdfffff7ffff7dffdf7ff7ffffff7dffff7ff7f7df7dfffff5f77ffffffdfffffff7ffddfdff7fffdffdffd7fffff7ff7ffffff7dfdf7fffff7df77fffffffffd7ff77ffff7dffff7dfffdffffdffff7ddf7ff7ffff7ffffdfdfffff7f77ffdf7fffdff7fffdffff5dffffffffd7ff7dff7ffff7ffffdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment791238 : Bracket 791238 (13536740597,13536794431) → Bracket 792262 (13534176288,13534230192) := by
  have hm : (compositeMask 791238 1024 divisors)%2^1024 = 0xf7fdf7ff5dffffffffffdfffdffdffffdffdff5f7ffffff7df7ff7f77dfdfffffff7ffffd7fffdffff75ffff7fd7ddffffffffd7ffffdfffffd77f7dff7fffffffffffffffffdfffff7ffdf7ffffff5ffffffdffffff77d7fffdfffffdfffffff7fff7fffffddffdffdfdfffffdff7ffdfffdffffff77d7fffdfffffff77dfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment792262 : Bracket 792262 (13534176288,13534230192) → Bracket 793286 (13531615554,13531669517) := by
  have hm : (compositeMask 792262 1024 divisors)%2^1024 = 0xfdffffff7fffff7ffffdffff5f7ffffdffffdff7dffffddfffffff7fffffdffffffffffffd7dff7ffdffff7ff7fdffdfff7ff7fdffffffffffff7fffff77fffff7fffdffffdffff77df7d7fdffdffffdd77f7fff7ff7f7ff7fffddf5fffff7f7fffffffdf5ffff7fffdfffffff7fff7ffdf7dffdffffffffff7fdf5f7fdf7ffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment793286 : Bracket 793286 (13531615554,13531669517) → Bracket 794310 (13528752035,13528806066) := by
  have hm : (compositeMask 793286 1024 divisors)%2^1024 = 0xfffffffffffffff7fdfdff7ffdd7fdffdf7ff7f77f77fffdf5fffff7ff7dfdfffff5f7fdffd7fdffff5ffdff7fffdfddffffff7ff7ffffdfff7fd7ffffff7fffff5ff7f7ff7fffdf7ff77dffdfdffff77ffffffff7df7ffdf7fdfffffff7f7dff7fffd7dffff75ffffffff7dfdfffffffffdffffdffffffffdf77dffffff77ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment794310 : Bracket 794310 (13528752035,13528806066) → Bracket 795334 (13526301202,13526355296) := by
  have hm : (compositeMask 794310 1024 divisors)%2^1024 = 0xf7dfffdfdfffffffffff5ffdf7fff7dfdfffdffffff7ff7fdffdf7fffd77ffdd7dfffffffffffdfffdf5f7ffffffff77ffffffd7fffffffdf5fffffffffffdffffffffffffdfffffff7d7ffffffdffff7fffff7fd77ff7fffffffffff7dfdff7ff7dfdf7dfffff7fffdfdf75fffff7ffffffff7dfdff7dffffdfffff7ffdffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment795334 : Bracket 795334 (13526301202,13526355296) → Bracket 796358 (13523751974,13523806133) := by
  have hm : (compositeMask 795334 1024 divisors)%2^1024 = 0xffffd7ffffffddffdfffffdfdffdfffffff7fffff77f77dffffdff5ffff7ffffffdfffffddfffffffffffff7f77ffddfffffffdd77dfff77ffffffff7dffffffffff5fffffdd75ffffffd7fffff7fdfff77dfffffdffdf5f75dffffffffff7ff7f7ffffffdffdf7dff7ffdff7ffdffdf7ff7ffffdfffffffffffffffffff7df7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment796358 : Bracket 796358 (13523751974,13523806133) → Bracket 797382 (13521036714,13521090939) := by
  have hm : (compositeMask 796358 1024 divisors)%2^1024 = 0xfffffdf7ffff7ffffd7ffffdf7f7fffffffffffffffdf7ffffffdff7fffdffdffdffffffffff7ffdf75ffdf77f7ff7dfffff7ff5fffdfff75ff7fffffff7ff7ddfff75ffffffdf7ff5ffff77f7fdfdfffffffffd7fdf7dfff7fff7fffff7ffdffffffdfdffddf7f7ff7fdfff7fffff7dffffffdfddfffffffff7fffddfdf7fd7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment797382 : Bracket 797382 (13521036714,13521090939) → Bracket 798406 (13518359482,13518413775) := by
  have hm : (compositeMask 797382 1024 divisors)%2^1024 = 0xdf7ffdff7fffffffffdffdffffff7ffffdfdf7dfffffdd7ffffd7dffdf7ffffdfddfdff7ffff77f7fdfddfdfffdffffdffffffffdff7ffff7fdfff7fff7dfff7fdffff7fffdffff7ffff7fffffffff7dffffddfff7fffdff7ff7f7fffffffdfff7dfffdffff5ff5ff5f77d7fdfffffff5ff7fffff7ffffffffff7ff7fffdff7d := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment798406 : Bracket 798406 (13518359482,13518413775) → Bracket 799430 (13516159890,13516214242) := by
  have hm : (compositeMask 798406 1024 divisors)%2^1024 = 0xdff7fffffffffff7d7fffdff7ffff7dd7fdfffffffdffffffffdd7ffffffffffdffffddffffffffffdff5ffffffd7ffffffdff7fffdffffffffff7fffdf7f7dffdfffffdfffdfffffffffffdfffffdffff7f7fff7dfff7fdfff7ff77dfffffdffff5f7ffffff7ffdfffffff7ffffffff7df77ffdfffdf7ffff7fdfdffffffff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106

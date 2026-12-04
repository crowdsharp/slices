import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment507265 : Bracket 507265 (14467631161,14467666728) → Bracket 508289 (14463300993,14463336628) := by
  have hm : (compositeMask 507265 1024 divisors)%2^1024 = 0xfffebffbfffbefefbfeffffffbfffbffbffffffeffffffbefbbffeffffffffeeffebfefffffffbfbfefefffeffffaffbeffffbffffffffffbffbeffefbefffebffffefffbfffffbefffefbfffefbfffffeffbfffffbfbeeffffbffeffffffffbffffbafbffffffefffffffbfeffffeffffbffbfebfebfffeffeeffeffeffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment508289 : Bracket 508289 (14463300993,14463336628) → Bracket 509313 (14459094410,14459130111) := by
  have hm : (compositeMask 508289 1024 divisors)%2^1024 = 0xfffeefbeffffbfffffbffbeffffbffffffffffffebfefffbffffefffbfffbfbfeffffffbbffffffffbffeefeefbfbffbffbeefaffffffffbffffbefffffefbffbfeffffbffffffffffbfffefffefffffffeffffbefffebffffffffbaffbfbfeffffbffeefffbfeffefbffffbffbefffffffffeffffefbbffeffffbbfffffeeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment509313 : Bracket 509313 (14459094410,14459130111) → Bracket 510337 (14454273948,14454309724) := by
  have hm : (compositeMask 509313 1024 divisors)%2^1024 = 0xfbffbfbffbffbfffbfffefbefefbfefffbbffffbffffeffffeffbeffffeffeffaefbeffebfffbfffffbfffeffffffbbffbfbfffeffafffffffbffbbffffbeefffffffeefffbfffbfffffeefbfbfffffbeebefffffbefbffeffbffffbffbfefeefbefefbffffefeffffffffeffffffefeffeffeeffffeeffffffbbffffffeffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment510337 : Bracket 510337 (14454273948,14454309724) → Bracket 511361 (14450087196,14450123035) := by
  have hm : (compositeMask 510337 1024 divisors)%2^1024 = 0xffbffeefbffffffefeffbfffeffffbefffbfebfefefffefafbfebffffffbffafffffbfffffeeffffbefffbeffeffefffffffffffaffbffbffbfffeffffffffffbffffbbefffbfeffffefbfffbfffffffffebfffbfbeffffffffffffffaebffffefaffefffebffffefffffffffffeffffbefafffffffffffaffffbbfffeffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment511361 : Bracket 511361 (14450087196,14450123035) → Bracket 512385 (14446191469,14446227370) := by
  have hm : (compositeMask 511361 1024 divisors)%2^1024 = 0xfffffffeffffeffeffbfffffbfffeffffaffffffffffbfffffffffbffffbfeffffffffefeffffffffbffbfffffeffaffefbffffffafffffbefffffeffefbfffefbfbfffbffbffffbfefefbffffffeffffffffbffbfbffbffffeffffffffebbfffffbffbfbbefffbfefeffffbbffbffffbfefffbeefbfbffffefeffffbbfffffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment512385 : Bracket 512385 (14446191469,14446227370) → Bracket 512645 (14444951331,14444987252) := by
  have hm : (compositeMask 512385 260 divisors)%2^260 = 0xeffffeffeffeebfebeeffffffbefbfefffbbefffffffbfffffbffeffbffffffef := by decide +kernel
  apply segment_sound_trim (width:=260) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment512645 : Bracket 512645 (14444951331,14444987252) → Bracket 512646 (14444951331,14444987252) := by
  have hm : (compositeMask 512645 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment512646 : Bracket 512646 (14444951331,14444987252) → Bracket 513670 (14440447792,14440483778) := by
  have hm : (compositeMask 512646 1024 divisors)%2^1024 = 0xfffff7f7fdfffffffff7ffffffffffffff77fffd7ffffff5f7fffffffdfddfdffdff7fffffddfff7df7ffffdf5dfffffdf7f7ff7fffdffffffffdfffffff75ff7ffff7dfffff7d7fffdfffdfdf7df7fdfff77ff5ff7ff7fffdfffffff5f77ffddfdffffffffff7dfffff5fffdf7fffdffdf7ffdf7fffff75ffffffdffdfdf7ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment513670 : Bracket 513670 (14440447792,14440483778) → Bracket 514694 (14435842462,14435878522) := by
  have hm : (compositeMask 513670 1024 divisors)%2^1024 = 0xfff7ff7fffd7dd7fff7fffffffffffdff7fffdffd7ddf7ffdfffffffffff7ffff77ff7fffdffffdffff77ffdff7ffff77ffff7ff7dfffff5dfff7fdffff7ffdff7ffffffdffffddf7ffdff7ff5ffff77d7ffffff7f77f7fdfff7fffffffdf7ffdf7fffdffff7fdfffffff5ff7fffffffffff7ff5f7ff7fdfddfdfffff7dfddf7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment514694 : Bracket 514694 (14435842462,14435878522) → Bracket 515718 (14431976174,14432012299) := by
  have hm : (compositeMask 514694 1024 divisors)%2^1024 = 0xffff7f7df77ffdff5ffdffff7fdfff7fdfdfffdfffffdffffdffdfffffff7fffffffffff7ffffff7ffff77d7ff7dffffffdffdffff7ffdffffffffff75dffffffffdffff7ffff77dfffffffdfffff5fffffffffff7fffffffffffffffffdffff7fdf7ffffffdfff7fff7dfdf7df7fdfddffffff7fdfff7ff7ddf5f7ffffdffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment515718 : Bracket 515718 (14431976174,14432012299) → Bracket 516742 (14427112750,14427148950) := by
  have hm : (compositeMask 515718 1024 divisors)%2^1024 = 0xfffdf7f77f7ff7fdf7ffff7fdffffdd7dffdff5fffffdfffff5ffff77fffdf7fffff7ff7f7ff75ff7ffdfffdfff7dff5ff7fffffddffffff7fdf7fffff5dfff7ddfff7fdf7ffdff7d77dfffffdffffffffdfff7fffff77fffffdf7fffff7fffff7fffdff7ff7df7ffffffdfff7ff77ffddffffff7fdffffdf75ff7ffff77ffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment516742 : Bracket 516742 (14427112750,14427148950) → Bracket 517766 (14422204806,14422241085) := by
  have hm : (compositeMask 516742 1024 divisors)%2^1024 = 0xffffdfdf77f77dfffffffffffffffffd7fffdf77df7f7ff7dffff75ffffffff5df5ffdf7fd7fd7fffffffff7dfddf7ff7f7dfffffdf7fffffffdfff7ff7fdf7ff7d7ff7ff7ddffff7df7f7fffdfffff7ffffffffddf5f7df7fffdfffffffffdffdffd77ffdff5fffdffffddfffffdf7dfffffdfdff7f7fdffff7ffffffff7fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment517766 : Bracket 517766 (14422204806,14422241085) → Bracket 518790 (14417975823,14418012167) := by
  have hm : (compositeMask 517766 1024 divisors)%2^1024 = 0xffdffdf5ffdd77f7ff7fffdff7fffffff7ffffffff7fdfff7fdfdffffffffdff7ff7ff7ffffffff5dffffdfffd7ff7dfffff5fffffffffff7ffdfffdffdfdfffffff7ff7fd77fffff5fffdffdfdffdf7fff7d7dff7ff5fffdfffffd7fdfffffff7fffdfdff7ffdffff7fffddfdffff7fffff77ff7ffffffdfdf7ffffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment518790 : Bracket 518790 (14417975823,14418012167) → Bracket 519814 (14413589778,14413626190) := by
  have hm : (compositeMask 518790 1024 divisors)%2^1024 = 0xffdf77dffff7fffffff77ffff7fdffdfdfffdffffddfffffdfdfffffdf77fffff5ffdffdd7ff7fdffdfffffff7fffff7dfff7ffffdfdff5ffdf77fffffffffdf7ffddfff7ff7fdffff5ff7fffff7fffffff7fdffffdff5ffdff7d7dfffdfffffff7dffffdfffff7d7ffffff7ffff7ffffdffff7fffffddfffffffdffff75d7ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment519814 : Bracket 519814 (14413589778,14413626190) → Bracket 520838 (14409435182,14409471659) := by
  have hm : (compositeMask 519814 1024 divisors)%2^1024 = 0x7fffff7fffffdfffffddffdffffff77ffddfdffdfffffff7fff5ff7ff5ffff7fffddffff5ffff7ffffffffffffffffffddfff7ddffd7fff7ff5ff7d77f7fdffffff75ff7dffdfffffffff7ffffff7ffff7fffffffffdfffff7dffdfdfffffff7ddffffdffdff5fffff7f7fffdfffffddffdfdd7fdffff7f7fffdfffffffffff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment520838 : Bracket 520838 (14409435182,14409471659) → Bracket 521862 (14404792662,14404829213) := by
  have hm : (compositeMask 520838 1024 divisors)%2^1024 = 0x7ffffffdffdf77fffd7ff7fdfff77dffffdfffdfff7ffffd7fd7fff7ffffffffdfffff7ffdff7dffd77dfdfffdf7dfdffdfffffdffff7ffffff5f7fff7f7dd7ffffff7ff7f7fdffff7ffdfffdfdffdfffffff7ffffd77df7f7fff7fffdffdffffffffffdffddf5fffd7ff7ffffff7ff5df7ffdfffff7f7fffff7ffffdfff7ff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106

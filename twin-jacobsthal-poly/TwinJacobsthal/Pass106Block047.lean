import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment909234 : Bracket 909234 (13263313103,13263374453) → Bracket 910258 (13260834785,13260896208) := by
  have hm : (compositeMask 909234 1024 divisors)%2^1024 = 0xfffffff7fdf7df5fffff7dfffffff5ffdf7ff7dd77fffff7fffdffffdffffffdffffff75fffffffffffff7ddf5ff7ff7ffddffffff77ffff7dffddfff7df7fffdf7dffffffff7dfddffffffffff7dffff5ffdfffff7ffffffdf5ff7f7fffffffff7fffdf7dfff7ffffff7f7fffddfdffffffd7fd7fd7fff5ff5f7ffffff7df5f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment910258 : Bracket 910258 (13260834785,13260896208) → Bracket 911282 (13258883984,13258945465) := by
  have hm : (compositeMask 910258 1024 divisors)%2^1024 = 0xfff7ffff7fff5dfdffff7ffffdf5df5ffdffff7fffdff7ff5ff7ffdfffffdf7fdffdfdfffff7fffff7fffdfffffff7fffffdfffffff77fffffff7fdfdffdf7fdffffddffffffffd7fffdfffffff7fffdffddf5fffdffffdf7fff7ffffffffddfffffffffffdfff75dffffff7ffffffffffff7f7ffffffffffffdffffffd7ffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment911282 : Bracket 911282 (13258883984,13258945465) → Bracket 912306 (13256702858,13256764404) := by
  have hm : (compositeMask 911282 1024 divisors)%2^1024 = 0xffffdffff7fffdffdffdff7dffff7dfff7dfffffffffffffffdfff7dfffff7f75fffdfffffdfffffffff7fd7ddfffffff7ffddf7ffdf7ff7fdffd7dffdffffffffdf77fffff7ff7ffddffdffff7d7fdfdf7fffff7ff7fffff77ffffffffff7ffffdffffddffffffffffdf7fff7fffdf7fffffffffdfdd7fff7ffdf7fdfdff5ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment912306 : Bracket 912306 (13256702858,13256764404) → Bracket 913330 (13254698754,13254760361) := by
  have hm : (compositeMask 912306 1024 divisors)%2^1024 = 0xdf7ff7ffffffdffffdffdfffffff7fffffffdf7fffffdffdffffffffdffffffffddfffffd7fdfff7ffffdffdf5ffdf7ff7ff7fffdfffffffffd7fdf5ffdff7dfff7fd7fffff7fdffffffffdfffffffffffffffffff5fffdffffffffffff7ffffdffffdf7fd7fdfff7ddf7ff5dffd7ffffffff77df7dfffffdffff7df7fffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment913330 : Bracket 913330 (13254698754,13254760361) → Bracket 914354 (13253045350,13253107007) := by
  have hm : (compositeMask 913330 1024 divisors)%2^1024 = 0xdffdffdf7ffffff7ffdff7ff7fffd7fffdf7ffffd7ffffff7ffffffdfff7ffffffffffffffffdf7ffdf7ffffdffff7ffffffffdff7ff7ffdffff7fff7ffff7fffffffffdffdffffffdffff7ffdfffdfff7ffffdfffffffffffd7fffffffffff7fdf5ffffffffffffff7fffffddffffff7fdf7f7ff77ffff7fffff7ffffffff7d := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment914354 : Bracket 914354 (13253045350,13253107007) → Bracket 915378 (13250727643,13250789369) := by
  have hm : (compositeMask 914354 1024 divisors)%2^1024 = 0xffdfff7fffffffffdff7fffdfffffdf5dfffffd7fffdd7dff7fffff7ffddffffff7fffffffffddfff77f7ff7ff7fdffffff7fdffffdff7ffffffffff7ddfff7df77ffdfffdfdf7ff7fd7df7fffffffff7dfdff7ff7ffffffffff7fdffff7fffd7ff7dff5ff7f7ffffff7ff5f7ffffdfff7fdf7ff7dfff7fffffffffffffd7dd7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment915378 : Bracket 915378 (13250727643,13250789369) → Bracket 916402 (13248615541,13248677323) := by
  have hm : (compositeMask 915378 1024 divisors)%2^1024 = 0xfffdffffdf7ffffd7fffdffffffdffff7ff5fffffffffd77fffff5df7f7ffffff7ff5f7ff7ddffffff7ff77f7fff5fffffffffdffff7ff7ff5ffffffd7dfffffff7ff7fffdffdfffffffffdfffffff7df7ffff7ddfffffdf7ffdfffffdffff7fdfdff5ff7ff5fffffff7fdfdf7dfffffffffdfdffffffdfff7ffffffffffdffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment916402 : Bracket 916402 (13248615541,13248677323) → Bracket 917426 (13246477197,13246539043) := by
  have hm : (compositeMask 916402 1024 divisors)%2^1024 = 0xffffdffffff7fffdff7ffff7dff7fffffdff7ffffffdfdd7fdfdff7ffffffdf7ffdf7ff7fffdf77ff7f77dfffffff5ff5ffffffffddffffff7ff7ffffdf5ffff7dffffffdfdffdffff77dffffffffffdf7fdfffffffff7ffffffdfffffdffffffd7fff7ff7f7ffffffdffdff7fffff7fffffddf7fffff7d7df7dff7fffff7dff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment917426 : Bracket 917426 (13246477197,13246539043) → Bracket 918450 (13244081897,13244143813) := by
  have hm : (compositeMask 917426 1024 divisors)%2^1024 = 0xfddf5ffffffff7f7fffdff7f7df7ff7fdffff7fffdffffdd7fffffffdfff7fdf7ffff7ff77f7ddfdfffff7dfff7fdffdffffff7ffffdfdffff7ffffdffffdfffffddfffffff7dffff7ffff7df7ddffff7dfff7dff5dfdf7fff7f7fff7fffff5ffff7fdffff7f77ff7dffff5ffff7fff7f7ffffffdf7fdfffffffdff5fffdffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment918450 : Bracket 918450 (13244081897,13244143813) → Bracket 919474 (13241949091,13242011072) := by
  have hm : (compositeMask 918450 1024 divisors)%2^1024 = 0xffffffdffffdd77f7fff7ff7ffffffd7ff7fffdf7ff7fffffffdfff77fffd7dffffffff7dfff7fff7dffff7fffd7ffffff7ffddfffffff5ff5f7fffff7fffdffdff5dfffffff7ffdff7ff7ffff7fffdff7dfffffff7dfdffddffdfff77fffffffffffdd7fffff7df7ffffff7fffffdd7fffdfffffdff7fffffff7fff7ff7ffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment919474 : Bracket 919474 (13241949091,13242011072) → Bracket 920498 (13239847856,13239909896) := by
  have hm : (compositeMask 919474 1024 divisors)%2^1024 = 0x7ffff77dfffffd7ffffdfddfdf7fff7dfff7fffff7fdfffffffdff5f7ddfffffff7ffdff7d77ffffffdffff5ff7ffdfffdfffffffffffff7ffdffff7fdfffffffdff7fffd7fd7fdfff7fd7fffdffdffdffffffffdf7dffdffff7ff7fd7ffffff7fffffdff5ffdfffffffffffdff7f7ffffdffffdffdffffffdffdfdfffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment920498 : Bracket 920498 (13239847856,13239909896) → Bracket 921522 (13237777958,13237840062) := by
  have hm : (compositeMask 920498 1024 divisors)%2^1024 = 0xf7fffd7dfffffddf7fffffffffff5ffffffdf7ffff7ffffdfffffffff7dffffffd7fff7f7fdffffdd7dfffff7ff7f7dff7ff7ffffffdffdf7fffffffffd7fff7df5ffffffdfdf7ddffffff7ffffffdfffff7dfff7fff7dffffdfffd7dfffff7f7fd7ff7ffffdf7ffdff7fffff5ff7fffffff7fffffffffff7ffffdffffdff7ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment921522 : Bracket 921522 (13237777958,13237840062) → Bracket 922546 (13235538418,13235600591) := by
  have hm : (compositeMask 921522 1024 divisors)%2^1024 = 0xfffdfff75ffdff5fffffdf7dffffffdfffffffdfffffdff7dffff5ff7ff7dffd7dfffff7ffdff7ffdf7dffffffffff7ffffffffffdfffffdffdf5f75ff7ffdd7fdf7fffffff7ffffffdffffffdffdf5ff7ff5fffdfffffff5ffff7fffffffdfdffff7fd7df77ffffffdffffff7fdffffddf7f7fffdff7ff7f7fffdfffffffffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment922546 : Bracket 922546 (13235538418,13235600591) → Bracket 923238 (13234161704,13234223915) := by
  have hm : (compositeMask 922546 692 divisors)%2^692 = 0xf7dfffffd7fffdd7dfffffdf77f7dfffdfffffffffffff5dffff7df7fffff7ffff7fffffffffdfffffdff7ffffffff7f7fffffffff7dffffff7fffffffff5ff7ff7fffdffff5ffdfffffdd7ddfdf7ff7fffffffff7ff7 := by decide +kernel
  apply segment_sound_trim (width:=692) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment923238 : Bracket 923238 (13234161704,13234223915) → Bracket 923239 (13234161704,13234223915) := by
  have hm : (compositeMask 923238 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment923239 : Bracket 923239 (13234161704,13234223915) → Bracket 924263 (13231898235,13231960516) := by
  have hm : (compositeMask 923239 1024 divisors)%2^1024 = 0xfffffbffffffffffbeffffbffffeffefffffffbfbbffeffbffefffebbefeefffffffeefbefeefbefeffbffbffeffffffffbfbfebfffbfffffbffffbfffbffffffefffffefeffbfbeffffffffbffbfffffbffeefeffaffefbfefeeffffffbbfbffffffeefffbbfbbfffffeefeffefffebffffefbfbffffebffffffffffffffbfe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106

import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment460862 : Bracket 460862 (14682574662,14682607161) → Bracket 461886 (14677801229,14677833796) := by
  have hm : (compositeMask 460862 1024 divisors)%2^1024 = 0xffffff7fffdfffffdfffd7ffffffffffffffffffff7fdfff75ff7fffff7ffdffdffff7ddffff7ff7f7fffffffff7ffdffffffdffdfffffd77fffff5dfff7ff7ffffdffffff7ddf7f7fd7fffff77ff7fffdf7fffffdfffdfdffdfffffddfffffdffff7f7fffffffdf5ffffffff7d7fffddf5f77fffd7ff7fffdf7ddffdffffdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment461886 : Bracket 461886 (14677801229,14677833796) → Bracket 462910 (14672850350,14672882982) := by
  have hm : (compositeMask 461886 1024 divisors)%2^1024 = 0xff5ffdf7fdfdffdff7ffdfffffffffffff7fffffffdf7dfdf7fff7ffff77dfdf7fd7ff7ffffdffff7ff7d7ff7fdf7ff7ffffffdf5ff7ffdfffffdf7fff5ff7f7fffff77ff7fffff7dffffddffffffffdfdfffffdffff7ffffdfdff7fffffff7fffdffff77df7fffdf7dffffff7ffffff7ffffffdf7dfff7fffff7ff77fffffdd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment462910 : Bracket 462910 (14672850350,14672882982) → Bracket 463934 (14667975681,14668008375) := by
  have hm : (compositeMask 462910 1024 divisors)%2^1024 = 0xfff5ffdfffd7fff7df7ff7fffd7dfffdffffdf7fffdff7df7fffff7dffff7ffdfffdfff7dff7dfff7fffffffdfffffff7ff7dfdff5ff7fffdfffffd75dfff7fffffffdffdfffffdffffddffff5f7fdf7dfdfffff7ff5ff7dffdf7dffff7f7fffff7ffffffffffffdff7ffffffffffffff5ffffffdffffdfffffff7dff7fffffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment463934 : Bracket 463934 (14667975681,14668008375) → Bracket 464958 (14662544795,14662577558) := by
  have hm : (compositeMask 463934 1024 divisors)%2^1024 = 0xf5ff5ffddf7f7ff7fffdfffff7ffdfffffdf77d7fffff75dfff75f7fffffffffdffdfffffdfffdffffff77ffdffddffffff77f7fd7fff7ffffffffddffdfdffdff7fffdf7ffffffd7fdffffdfffffdfffd7fffdff5fffdf7dfff7fffff7ff77fffff5ffffffd77d7fdfffffff7f7ff7ffffdfff7ff7fdfdff7dfff7fdfff7fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment464958 : Bracket 464958 (14662544795,14662577558) → Bracket 465982 (14657693985,14657726817) := by
  have hm : (compositeMask 464958 1024 divisors)%2^1024 = 0xf7ffffffdfffd7ff7fff7f7dfffffffffff7f7ff7ff7fd7fff7ffff7fffddffff7ffff7ffffdffffdff7dffdffffdfffffdf7ffffffdff7ff7dfffffffffffff7dfffffff7ffdffdfffffddf7ffffffff7dffd7fffdf7ff77dffdfffffffffffd7ffffdfff75d7fdffff7ffdffdffff7fd7ddf7ffff7ffffdf5dfdf7fdffffdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment465982 : Bracket 465982 (14657693985,14657726817) → Bracket 467006 (14653232560,14653265453) := by
  have hm : (compositeMask 465982 1024 divisors)%2^1024 = 0xdf7fffffffff7dfffffffdf77ff7ffffffffdf7fffffffdffff7ffdff7fffffddfff77df7ffffffffff7ffffd7ff7fffdfffdfffffdf7df7f7dff7ffff7fffffffdfffffffdff7fffdfff7ffffffff77ff7fffdfdff7fffdffffdff7df7ffddffffffffff7fffd7fdffff7ffdffff7ffffffddfdf77f7fffdff7dfdff7ffff7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment467006 : Bracket 467006 (14653232560,14653265453) → Bracket 468030 (14647842883,14647875852) := by
  have hm : (compositeMask 467006 1024 divisors)%2^1024 = 0x7fdfdff7fffff7ffdff7ff7ffdfffffdd77ff5ff5ffffffff7dfff7ffffffdff7fffff7df7f7fff7ffdff7f7fd7ff7dff7f75ff7dffffddfffffff7f7dffddffffddf7dffd75fffffdff7dfff7fffdffffffdffff7ffff77ff7ffff77fffffff7ffffd7fffff77ff7ffdffdfffffdf7fffddffff7fffd7fffdffffffffff77f7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment468030 : Bracket 468030 (14647842883,14647875852) → Bracket 469054 (14642591624,14642624665) := by
  have hm : (compositeMask 468030 1024 divisors)%2^1024 = 0xffff7dfffff7fffffdff7dfff7fffffffff7ffdf75dfff7fdfdff7ffff77ffdfffff7f7ff7ffffd7fffdff7df7dfdfffdf7f7df7fffddf7ffdf7ff77ffff7dfffffdffff7fdf5ffff7fdffdffdffff7fffffff7fffdffdf7ffffffddfffffff7ff7dffff7ff5fffffffffdfddfff7fff7dfff77ff7f75ffffffdfddfdff7ffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment469054 : Bracket 469054 (14642591624,14642624665) → Bracket 470078 (14638039547,14638072649) := by
  have hm : (compositeMask 469054 1024 divisors)%2^1024 = 0x7fffdffffdffff7ffffff7ffdff7ff7fffdffffdffdfffdffd7ffffff7f7fffdffdff7f7dffff7ff77dfffffdf7fffffddfff7fff7f7fffddfff7fffff7dfffff7fffd7ff7ffffff7ffdfffffff7fffdff7fffdfff7fffdff5dffdffffdff7fffdffffddffdfff7ff77f7fdffdfff7fffff7fff7ff7ffdf7ffffdfffffff7fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment470078 : Bracket 470078 (14638039547,14638072649) → Bracket 471102 (14632441262,14632474441) := by
  have hm : (compositeMask 470078 1024 divisors)%2^1024 = 0x7fd7fff7ff7ffff7fffffffdfdf7fffffffd7fdf7f7dfffffdffddf7ffddffffff7dffdffffffdfddfffffff7fffdffdfdfffff7ffff7dff5dffffdf7ff7fd77ffdffffffdffdfdff7f7ff7ff7fff5ff7f7ddfff7ff75ffdff7ffffffdffdfff7fff7ffdd7fffdfffdffdfdfffdfdf75f7ffffdffdf7f77fffdffffffffff5d7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment471102 : Bracket 471102 (14632441262,14632474441) → Bracket 472126 (14627477920,14627511168) := by
  have hm : (compositeMask 471102 1024 divisors)%2^1024 = 0xdffdfdffffffffddf7dfffffdfdfffff7ffffffffdff7dffd7dfffdf7f7ffffdffff7df7fffff7ffdffdff7ff7ffff7ffffff5fffdf7ffdf75ffdff7f7ffffd7fdfff77fffdffff7ffdf7ff7ff7dfffdf7ffdfffdffdfffffffddffd7ffffffff7fffffffff7ff5fffd77fffdf7ff7fffff7f7fff7dfdf7ff7ffffd7ffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment472126 : Bracket 472126 (14627477920,14627511168) → Bracket 473150 (14623021618,14623054930) := by
  have hm : (compositeMask 472126 1024 divisors)%2^1024 = 0xdf7fffff7fff7ff7ffffffffffffffdf7ff7fff7ffffffdfffffd7fff7ff5fffffdfffffdffdff7dfff7fffdf7ffffffdffdff7ffff7fd7ff7ddffff7fffffddfdffffffff7fffff7ff5fffd7fffdfffffffffff7f7ff7ffffffff7fdffdf5fffff7ffff7fff5ffdff7f7ff7fff7ff7f75fffffffffffff77fffffddfdffdf7d := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment473150 : Bracket 473150 (14623021618,14623054930) → Bracket 473970 (14618946008,14618979379) := by
  have hm : (compositeMask 473150 820 divisors)%2^820 = 0xffff5ffdff5dffdffdffdffffdf77fffdf7ffffffffff7ffffff7fffd7ff7ddffffffffffffffdffdfff7fff7dfff7fffdfffffff7fff5dfdf7ddf7fffd7dffff7fd7ffffdfdffffffd77fffff5fffffdf7fdffff7dfdfffff7ffffffdfdfffd77dffff7dfdff := by decide +kernel
  apply segment_sound_trim (width:=820) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment473970 : Bracket 473970 (14618946008,14618979379) → Bracket 473971 (14618946008,14618979379) := by
  have hm : (compositeMask 473970 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment473971 : Bracket 473971 (14618946008,14618979379) → Bracket 474995 (14613770709,14613804154) := by
  have hm : (compositeMask 473971 1024 divisors)%2^1024 = 0xffefbfffeffbfbbefefbeefeffffffffffbfefeffffffebffffefeffbffbefffbffffffaffffffffeefeffeffffbfeffffffffebfebffbfefbfbffffffeebeffeffffffffefbbffffbffffebfeffffeffeefbfffefeeffffbfffffefffffbfffeffefffbffffffbeffefefbfefeffffbfffffbbffeffbefbfbffbfffeffefbfe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment474995 : Bracket 474995 (14613770709,14613804154) → Bracket 476019 (14608424437,14608457962) := by
  have hm : (compositeMask 474995 1024 divisors)%2^1024 = 0xffbffbeffffbfffbfffffbefbffeefbfbfebfffeffffbbefefffefffbbffbffeefafffffbfbfffffbaffaffbffffbfebfffafbfffbffeffffffffbffffbeffeffffffefffbffbfffbffafbbffefffffaffafffeffffaeffffffbbfbeffaffffffefffbfeffefffffffffbfefeefbfffffffbeffaffbfbffffefffbffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106

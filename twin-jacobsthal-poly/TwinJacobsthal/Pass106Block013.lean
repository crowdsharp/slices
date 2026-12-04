import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment386877 : Bracket 386877 (15083322758,15083350356) → Bracket 387901 (15077872316,15077899975) := by
  have hm : (compositeMask 386877 1024 divisors)%2^1024 = 0xffffffffffeefffbfffffffffbfbfeffffbffefbfffbefffbfffffbaffffbfffeffbfbfeffffffbfeffffffbffffeffffefbfefffffffbffeffeefffffffbeffffffbffffffeffefffefbfffffeffefbfeffffffbfffffbaffbffeefeffbffeffffffeffffefbefbfffffbfffbffeffbffeebfefffbffffffffbefffffffbbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment387901 : Bracket 387901 (15077872316,15077899975) → Bracket 388925 (15071895167,15071922885) := by
  have hm : (compositeMask 387901 1024 divisors)%2^1024 = 0xfffffaefbffbffffbffffefffbfeffffeefeeffffefffffffbfffbffaebfffefffefbffffffefffffffffffefbfffffeffeffbffffbfefaefbffbfffffffffffffbffbfffeefbffbfffffffbeffefffffeefffbefffefbffffbfffffbaefefbbfffffefffefaffbfffefffbfefbfffffffffefffffffeebbffeffffffffeebff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment388925 : Bracket 388925 (15071895167,15071922885) → Bracket 389571 (15067713932,15067741696) := by
  have hm : (compositeMask 388925 646 divisors)%2^646 = 0x2bafffffbebbffefbfffffbbfffefffbfeffffffffebfffeffeffefffffffffffffbaffbffeefffffffffbbfbffffffefffebbeffefefffffefbffbfefbfffffeffbeffebbffffbffbffffffafffffeebf := by decide +kernel
  apply segment_sound_trim (width:=646) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment389571 : Bracket 389571 (15067713932,15067741696) → Bracket 389572 (15067713932,15067741696) := by
  have hm : (compositeMask 389571 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment389572 : Bracket 389572 (15067713932,15067741696) → Bracket 390596 (15060994582,15061022420) := by
  have hm : (compositeMask 389572 1024 divisors)%2^1024 = 0xfffdffffffdfff7ff7fffff77d77f7fff7ffdffddffd7df7fff5fffdf7f7df77ffff7fff7fffdfdffff7fffffffff7ff5ff7d7ffffffddf7fffffff7dd7ddfff7dff7fffff7fffffffffd7fdfdff7ffddf7dfff77ff7f7df7fffff7fffdff7ffff7ffffdf7f7fdffdffdf7ffff7fdfff7ff7fffff77f7ffffdfdfffffff7ff7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment390596 : Bracket 390596 (15060994582,15061022420) → Bracket 391620 (15055065236,15055093144) := by
  have hm : (compositeMask 390596 1024 divisors)%2^1024 = 0x7dffffffff7fffffdfffdffff7fffffff7fffffffd7fdfffffffff75df7f7df7fff7ffdf7ffffffdff7f7fdfffffd7fff7ff5ffff7ffffdfff77f7fffdfffdfff7ffffffdf77dfdffff7fd7fdffff5fffff7d7dffffffffffffffddf7dfdffff7ffffdfdffdffff7fdffff7ff7f75ff7dfff77ffffffd7fffdf7ffffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment391620 : Bracket 391620 (15055065236,15055093144) → Bracket 392644 (15048309415,15048337398) := by
  have hm : (compositeMask 391620 1024 divisors)%2^1024 = 0xfffdffff7ff7dfffffdffffdf7ff7ff7fff7ffdffddf7fffff7dfff7fffffffdf7ffff7ff77f7dffdfffff5fffd7fd75ff7ff7dffdfddfdfffffdffff7ddf7ff7fffd7fd7ff7fffdff7dffffdfffff7ff7ff7ffff7dfffff7fffdfff77ff5ff7dffdfff7fffff7dfffdffdfffffffdd7ff7dfffdf7fffd7ff7fffdfffff7f77f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment392644 : Bracket 392644 (15048309415,15048337398) → Bracket 393668 (15041497933,15041525990) := by
  have hm : (compositeMask 392644 1024 divisors)%2^1024 = 0x7fffdffdfdffff7fffdf75df7ffdf7fd7fffddfffffff7f7dfffff7ffffffffdff5ffff7ddffdfffffff7ffff7fd7ff7fff7ffdff7dfffffffdf7ff77dffffddfff7dfffdffdf7dfff75dfff7ffffff7ffddf7fffff5ffdf7dffffffd77ff7fffdfff7ffffdf5ffdf77fffd77ffffffff7d7fffddfff7fffff7ffffffdf7fff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment393668 : Bracket 393668 (15041497933,15041525990) → Bracket 394692 (15035698481,15035726604) := by
  have hm : (compositeMask 393668 1024 divisors)%2^1024 = 0xffffdfffffff7dd7ff7fffdfffff5f7ffffdffffdf7fff7dffdfdffffffdffffffffff5fffdfffffd77dfffffff7f7ffffff7ffff7ff7fdfdffff7ff7fdfff7fffdffddfffffdf7fffff7fffffdff7ffdff7ffff7ff7fdfdffdfffdfff7fff5ff7fffdfffffff7f75df7fffffffffffdffff7fffdffdff7ff7dfddffdfff7df7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment394692 : Bracket 394692 (15035698481,15035726604) → Bracket 395716 (15029459799,15029487993) := by
  have hm : (compositeMask 394692 1024 divisors)%2^1024 = 0xfffdfff7fdf7ffdfffffff7dff7ffdfffdfffffffff7ddffffddffff7fffffff7ddf7ff5fffff7fffff7dfffffffffffff5ffdf7fdf7ffdffdff7f7ff7ffffffdff5fffdfff7ff7ddffff7d77ffddffffdfffff7f7ff77ffffffdf7dffd77ffff7ff7fffffffdffff7fffdfffffdfdff5d7fffff7ffffff7ff7f7dd7ddffff7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment395716 : Bracket 395716 (15029459799,15029487993) → Bracket 396740 (15023544180,15023572443) := by
  have hm : (compositeMask 395716 1024 divisors)%2^1024 = 0xfdfff7ddf7fffff7ff7ffff7fdf5f77fffdffffddfff7fff7dfdf77ffdfffffff7ffffffdf7dff7ffdffffffff5dffffddffffff7ff7fd7dfffffdff7ff7f7ffffdfff75fffdfdfffdfffffffff7ff77ff7ff7fffdffff5ff5ffffffdfffffff7ff7dfffffffdffdffdf77ffdfffff5fffffffffff7ffffffff7fffdfddffff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment396740 : Bracket 396740 (15023544180,15023572443) → Bracket 397764 (15017873235,15017901559) := by
  have hm : (compositeMask 396740 1024 divisors)%2^1024 = 0x75d7ffffdf5fffffdff7ffdfffffff7fdffffffffdf5fffff7fffd75fffff5fffffddffffdff7fffffdd7fffffffffff7dffddf7ffdffffffff5dfdf7fffff7dfffdfff7df7ffffff5ffffffd7fffff7ffffff7dffffdff7df7ffdff7ffdfffdfff7ff7fffdf77df7ff7fffffff75ff7ffffffffdfffffffffffffffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment397764 : Bracket 397764 (15017873235,15017901559) → Bracket 398788 (15011766052,15011794446) := by
  have hm : (compositeMask 397764 1024 divisors)%2^1024 = 0xffff7ff7ffffff5ffff7fffdff5ffdffffffffff7dff5ffff7fdffdffdfdf77ffffffdffff7ffdd77f7fffdffff7dff7ffdfffffdffddf7d7fff7ff7f7fff7ffdf7dffdfffff7f7df7ffffffff7ffffdf7ffdff5dffffff7fdfff77dfff7ddf7ff7ffffffdfdff7ff7ff7fffdfff7fdfffffff7fffdffffdffff77f7ffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment398788 : Bracket 398788 (15011766052,15011794446) → Bracket 399812 (15005526807,15005555273) := by
  have hm : (compositeMask 398788 1024 divisors)%2^1024 = 0xffffdf7dffdfddffff7f77f7ffffff5ffdff7ffff77fffffddffdfff77df7ffdfffdfff77fffff7d7fdfdffffffff7dfffffdf5ff5ff7fffffdfffffffffffffffff5df7f7ffffd7ff7dfffffdfffdfdff7ff5ffdf7fffff7ddffff7f77f7fff7ff7f7fffffffdffdfdffffffdfdffddfff7fff7fffff7dfffffdffd7dffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment399812 : Bracket 399812 (15005526807,15005555273) → Bracket 400836 (15000204801,15000233331) := by
  have hm : (compositeMask 399812 1024 divisors)%2^1024 = 0xfff7fffffffffffffff7dfff7fff5ff7f7ffffd7ffffdf7f7fffff7ff7ddffff7ffff7ffffffff7fffffffffdff7ffdfffdffdffdfdffff7fdffffffffff7f7fdfdf7fdf7ffdfffdffd77dffffdff7f7ff7ffffffdf7ffffff7ffdfffdf7fffd7fff7fffd7ffffdffffdf77fffffdffddfffffd7ff7ff7fff7fffd7fffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment400836 : Bracket 400836 (15000204801,15000233331) → Bracket 401860 (14994972871,14995001461) := by
  have hm : (compositeMask 400836 1024 divisors)%2^1024 = 0xfffff7ff7ffddffffffffd7ffffff7fffffff77fffdffff5ffff7ffffd7fffffffdf7ffff7fff7ff5ffff7ff7ffffffddfffffffffffffdf77ffdffdff7fffff7dffdfdff5fffff7f7ffffffff7df7ffffdfdfffff7dffdffffffffff7dffdfff7fdfdffddfff7fdffdffffdffffffff7ffdf7ff77fffff7fffffff7ff7ddffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106

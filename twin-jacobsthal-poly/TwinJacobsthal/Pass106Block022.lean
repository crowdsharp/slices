import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment521862 : Bracket 521862 (14404792662,14404829213) → Bracket 522886 (14400215920,14400252543) := by
  have hm : (compositeMask 521862 1024 divisors)%2^1024 = 0xd7fdfff77ffdff5fffdfffffdfffffd77f7ff7fffdffddfff7fd77ff5fffff7ffdfffff7fffffff7fff7ff7fffd77ffff7fffdff7ffff7fdffffff77fffdfdff5ffffffff7ffdf7ffffff7d7ffffdfdffdf75fffdffdfdfffffdf77ffffffdfff7ffffffddf7ff5ffdff7ffff7fffdf7ff7ffffffffffff7dffffdf7fdf5ff7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment522886 : Bracket 522886 (14400215920,14400252543) → Bracket 523910 (14396364887,14396401573) := by
  have hm : (compositeMask 522886 1024 divisors)%2^1024 = 0xddffffff7fdffffdffff7ffffff7f7fff7dfddffff7ff7ff7ffffffff7f75ff7fffd7dffffffdf7ffff75ffff7fd7ffffdfdffff75fffffddffffff7dff7ffdfffdfffffff7d7fff7fffffdff7ffffffff7fffffffffdf7dfffffff7f7fffffffff7ffff7ff77ffffffffff7fffdff7ffdffff7ffffff5ffddfffffdfffffffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment523910 : Bracket 523910 (14396364887,14396401573) → Bracket 524934 (14392412207,14392448958) := by
  have hm : (compositeMask 523910 1024 divisors)%2^1024 = 0x7ff7ffffdf7ffff77df7fffffddfffffd7ff7ffffffffffdffdfffffdf7fffd7ff7ffffffff7fffffffdf5fffffffffffffffff5ff5ff7ffffffffff7fffff7fff5fffff5ffff7fff5df7fffffff7ffffdffff7f77ffdffdff5fffd77f7fffdfffff7fffffddf7ffdffdf7fdfdf77dffffffffffff7fdffff7ffff7ff7fdffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment524934 : Bracket 524934 (14392412207,14392448958) → Bracket 525958 (14387646752,14387683581) := by
  have hm : (compositeMask 524934 1024 divisors)%2^1024 = 0xf75ff7ffdff7ffff7dfffd7ffffffdfffff7f7ffffff7f77ffffffdfddfdf77ff7ffff7dfffff7f7fffffffdfdf7fdffdfffffff7f77ff7fffff5fffffdf77fffdf5fffff7ff7dffd77ff5f7fffffffff7ffdffffffffff77df7ffff7ff7fdf5fffffddf7ffdf7fdffffff7fffffffffffffdfff7ff77ff5fffd7fd7dd7fdf5f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment525958 : Bracket 525958 (14387646752,14387683581) → Bracket 526982 (14383001684,14383038587) := by
  have hm : (compositeMask 525958 1024 divisors)%2^1024 = 0xffffdf7dfdf7dffff77ffffffffdffdf7fff7d7fffffffffff77ffddffff5f7fff7f7dfffff5ffdff7d7ff77dfdffff7fffdff5ffffffdffdffffdff5fffdfffffdf7ff7ff7dffffff7ddf7f7dffffffffffffffdff7d7dffdfffff7fffdfdff7ffdf77ffffffd7fffdffff77ffffffdfff75dffd7ff7fdffffffffffddffff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment526982 : Bracket 526982 (14383001684,14383038587) → Bracket 528006 (14378912229,14378949200) := by
  have hm : (compositeMask 526982 1024 divisors)%2^1024 = 0xf7f7dd7fffffffff7ff7f7ff7ff7fff7ff7fffdfdfffffdff7dfff7ffffffff77f7ff7ffffff5ffffffdfffffffff7ddffffddfdff7fffdf7fffff7fffffdffff7ffffffff7df7ffffdfddfdf7ff77fffff7dfff7dffffffffdff7f7ffffdfff7ffffff5dfffffdf7ff5fffdfff7dfffffdffff7fd7df77fffffffffffff77ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment528006 : Bracket 528006 (14378912229,14378949200) → Bracket 529030 (14374995157,14375032194) := by
  have hm : (compositeMask 528006 1024 divisors)%2^1024 = 0xdffffddffdffff5dffffdffff7fffdffffffd77ffdfffffff7fd7fdffdfdffdfffdffffffffffdff5fffdffdf7dfdffffffd7dffdffffffffffffdfffffffdfffd7fffddffff7ffffffff7ffdf7fd7fdfdff7ffffffffff7ff77ffdff7fffffdfffdfffffdf7ffff7dfffffddffffff7ddffffdff7dfffffffff7fd7ffffff7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment529030 : Bracket 529030 (14374995157,14375032194) → Bracket 530054 (14370652373,14370689481) := by
  have hm : (compositeMask 529030 1024 divisors)%2^1024 = 0xdff7ffdf77fffdffdf5f7ff77fffdf7dfffffffffffffdfffffdffff7fdf5dfffffffffffffddf7fffdfff7fff5df7f7fff7f7ff7fffdfffdfffffd7ffffffdfffdffd77fffff7fffdfffffffffffd7fdffff7ff7fffff7f7dfffdfff7df7ffffff5ffdffff77f7fff7ffffffd7fffff77fffff5f77ffdf7ffffffffffd7df77 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment530054 : Bracket 530054 (14370652373,14370689481) → Bracket 531078 (14366373377,14366410554) := by
  have hm : (compositeMask 530054 1024 divisors)%2^1024 = 0xfdffffffdffffdf7ffffff7df7f7ffffdffffffffdfff7ffffff7f77dfdf77fffffdff7fffff7dfff7fd7fdffff5ff7f7fffff7fdf7ff7fffffff7dd7ffffffdffff7fdf5dfff7df7ffffffffffffddfff7ffffff7f77ffffffdf7ffdf77fffffdf77ffdffdf7fd7ff7fdffff7df7ffdf7fffffffdf7f7ffffffff7dfffffdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment531078 : Bracket 531078 (14366373377,14366410554) → Bracket 532102 (14362482270,14362519505) := by
  have hm : (compositeMask 531078 1024 divisors)%2^1024 = 0xdf7fffff7f7ffffff7dffff7f77f7df7fffffffffffffdfdff7fffff7dfdf7fdf7f7dd7ffffdf7ffffffffffffffdfffffff7ff7fff7dfffffff7dfdff5fffff7f7fd7fffddffffff7fffff7fff7fffff7fffffffffffffffffdfffffdf7ddf7dfffffffdffdf7fffdff7ffdff7fffffdf7fffff77dffffdff7ff7fffd7ffffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment532102 : Bracket 532102 (14362482270,14362519505) → Bracket 533126 (14358114352,14358151655) := by
  have hm : (compositeMask 532102 1024 divisors)%2^1024 = 0xfffdfffff7ff7ffdff5ffff7ffffd7ddf7ff7ffffffd7ffffffdffdfffffffffdfff77fffffdffdff7ff7d7fdfff7dffdf7fffff7fffddffff7dfffffdf7ff5ffdd7fffffffff7ffdff7d7dfffff7ff7ffffffff5dfdffff77ffdffdffdf7fffff7fff5dfff7dfffffdf7fdf7ff7f7fffffffffdf7ddffffddf7ff7fffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment533126 : Bracket 533126 (14358114352,14358151655) → Bracket 533150 (14358006626,14358043931) := by
  have hm : (compositeMask 533126 24 divisors)%2^24 = 0x7ffff7 := by decide +kernel
  apply segment_sound_trim (width:=24) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment533150 : Bracket 533150 (14358006626,14358043931) → Bracket 533151 (14358006626,14358043931) := by
  have hm : (compositeMask 533150 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment533151 : Bracket 533151 (14358006626,14358043931) → Bracket 534175 (14353810238,14353847610) := by
  have hm : (compositeMask 533151 1024 divisors)%2^1024 = 0xbefffffffbfffffbffbfefffbbffeffaefffbfefbefefbbfffebeefffffffefbffbfffbefefffffbffffbeffbffbfbfffffbffffffeffbffeefaffffbffffefffffffbfbfffffffffbffbfbfffffbeffffffffbfffffffffffefbeffffffffbffeffbfffefeffbfffffefbbffefbfffffffebbfbffbfefefbffffebffbfeffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment534175 : Bracket 534175 (14353810238,14353847610) → Bracket 535199 (14350052355,14350089776) := by
  have hm : (compositeMask 534175 1024 divisors)%2^1024 = 0xfbffbffbfefeffffbfeffffeefffffffffbfffffbbffefbfffffffffefffffbeffefeffbfffffbeffffffbeffaffefffeffeffffffffffffffefffffffeffbfffffeffaffaffbebffbfefbffffbbeffffbfffffbfffeffffeffffbfffffffefefffffeefffffffeeffffffbffbeffeefbfffefffffffbffbffbfffefeeffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment535199 : Bracket 535199 (14350052355,14350089776) → Bracket 536223 (14346035030,14346072513) := by
  have hm : (compositeMask 535199 1024 divisors)%2^1024 = 0xefbfeffebfffffffffafbffffffeffaffeffffbfebeffffffefbfffefeffffbeffbffeebfffefffffffffeffffaffbffffffffeffffbfeffefffbeffbffeffffbffbfffefbbeffffffbfeffffaffffbfffafffffeffffbeffeffeffafbfffffffffffffffffffefeeffffffbfebfffbffefffefffffffbffffffefbfbfeffeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106

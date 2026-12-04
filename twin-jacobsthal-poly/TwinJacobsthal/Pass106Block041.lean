import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment815814 : Bracket 815814 (13476048611,13476103996) → Bracket 816838 (13473671538,13473726988) := by
  have hm : (compositeMask 815814 1024 divisors)%2^1024 = 0xffff77dfffffffdff7dffffdffffffff7dffd7ffffdfff77fffffffffffff75f7ffffdffdfdffff7ffffdfffffff7fffdfdfffdffffff7fffff7fdfff7ff7ff7ff7ffffffffffdffffdffdffddf7f7dffdfffff7d77fffff5ff7f7fdffdfff7ffffffddf7fffdfffffff7ff7ffdff7ffdf7fdffffff7dfffff7fffdffffdff5f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment816838 : Bracket 816838 (13473671538,13473726988) → Bracket 817862 (13471067038,13471122562) := by
  have hm : (compositeMask 816838 1024 divisors)%2^1024 = 0xfffff77ffdfffffff7ddf7f7ff7ffffffdd7fd7ff7fffdff7fffdfff7fffffffdffffffffdf7ff7ffff7fdffffffffdffffdf7fffff7fffff7dfffffdfffff7ffff7dff5fffdffdffd77ffffffff7fffffdffffffdfff7dff5dffffddffdffff7df7f7ffffd7fdffdfff7fffffffffdff7ffdf7ff7fd7dffdffddfff7fd7fdf5 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment817862 : Bracket 817862 (13471067038,13471122562) → Bracket 818886 (13468861272,13468916856) := by
  have hm : (compositeMask 817862 1024 divisors)%2^1024 = 0xffffffffffff7fdf5f7fffffffffffffffffffffdf7fdffff5dfffffdfffffffff7fffdfffff5ff7f7ffffffffffff7ffffffff7ffff7fffff7fff7ffdf7fdffdffdf7df5ffdffff7dffddf7fffffff7fdfdffdfffffff7fff5ffffffdffffdff7ff5f7fffffffffffffffff77dfffffdfdffffffdffff7ffdf7dff7d7ff7ddf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment818886 : Bracket 818886 (13468861272,13468916856) → Bracket 819910 (13466100025,13466155682) := by
  have hm : (compositeMask 818886 1024 divisors)%2^1024 = 0xffdfffffffffff7fffff5dffdffdffdf7f77f7ffffd7fffdffff7fdffff7ffdf7dffff7fd7fdfff7fdffffdfffffffffdfff7ddf5dfff7fdf7f7df7dffdff5fffd7fff7dfffffffffffd7ddffff7fffdfdff5ff5ff7fffffffffdfff7dff7f7fffdfffffff7fffdff7ff7fffff7d7ff7fff5fffff7f7ddffdffffffffffff7fd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment819910 : Bracket 819910 (13466100025,13466155682) → Bracket 820756 (13463933372,13463989090) := by
  have hm : (compositeMask 819910 846 divisors)%2^846 = 0x37dfff7fdffdffffdff5fffff7f7df7fdfdff7ff7ffff7fffdffff77fffffffffff7f7ffffdffff7ff5fffd7fdfffffffdf7ff7dff5ff5fffffffffdf5fffffdd7fdfdff7ff7ffdff7ffdfffffff77ff7f7fff7ffff7dfffdfff7ffffffffffd7ff7fffffffdf7fffff5 := by decide +kernel
  apply segment_sound_trim (width:=846) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment820756 : Bracket 820756 (13463933372,13463989090) → Bracket 820757 (13463933372,13463989090) := by
  have hm : (compositeMask 820756 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment820757 : Bracket 820757 (13463933372,13463989090) → Bracket 821781 (13461638312,13461694091) := by
  have hm : (compositeMask 820757 1024 divisors)%2^1024 = 0xffbffbefbefffffffffffffffefffbffbbefffffffffbffffffefffffbfffffffbffbfefeffaffbebfefefffffffbffffffbeffffffffffeeffffbffefbfeffffbffffffffffffebfffffffefbffefbbffbfffeffebfefeffefbeefffbffbfffffbefbffffeffefffffffbeffebeffbfffeffffffffeffffffffffeeffffffbb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment821781 : Bracket 821781 (13461638312,13461694091) → Bracket 822805 (13458757370,13458813223) := by
  have hm : (compositeMask 821781 1024 divisors)%2^1024 = 0xbfebfeffffaffffbbffbefefffefbfbfebbffffffffbffffbbfbfebeffbffeebfebffffeffffffffffffffffffffebfffffbfffafbbfffefffbbffefbeefffbefffeffffbeffffeefafffffefbffffebafffffbfbfffeffffffffbffbfffeffefffffebbfbefffffbffffffebffffffbffeffffbfefeefbfffefbfbfefafffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment822805 : Bracket 822805 (13458757370,13458813223) → Bracket 823829 (13456174864,13456230786) := by
  have hm : (compositeMask 822805 1024 divisors)%2^1024 = 0xffbffffbfebfeffffbffbeffebaefefbfffffbfffbffbfbefffebfffeffbfffeffffefbefffffbffffbfefafffffefbbfffffefffffbfffffefffefaffeffffffeffffffbffbfeffffaefbffbfffeffffbefefffefffffebfeffffffffffffffffbfffeffffeffaffefffebffffeffffffffffbefeefaffffffefffbfffaffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment823829 : Bracket 823829 (13456174864,13456230786) → Bracket 824853 (13453824456,13453880440) := by
  have hm : (compositeMask 823829 1024 divisors)%2^1024 = 0xffbfeffeffffefffffaeffffeefeffffbffffebfffbffaffffbbefffffffeffffbffffffbfffffbfbfffeffeefeffeffffbfffbeffffbeffebefffffffffffffbffffffffffffbeffeffffffffebbffffffffafbbfffffffbfefffbfffffbfffeefefbfffffbfeffeffffeeffeffebefffffffffffeffbfffffeffffffffaffa := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment824853 : Bracket 824853 (13453824456,13453880440) → Bracket 825877 (13451118740,13451174797) := by
  have hm : (compositeMask 824853 1024 divisors)%2^1024 = 0xffffeffffffebefffffffbffbfffbffeffbefffffefeefeffbfffefffbfefffffebfffefffefffffebbffefbfffeffffbffbffbfffffbbfffefeffbefeffffffefefbbefeffffffefffbaeffffbffbeffeffffffbbebffffffefffffffbffffebeffffffefbfbfebfffeffeffbeffffaeffffffbbfbeffeffbffbefffffffeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment825877 : Bracket 825877 (13451118740,13451174797) → Bracket 826901 (13448547208,13448603331) := by
  have hm : (compositeMask 825877 1024 divisors)%2^1024 = 0xffffbbffbfffeffffbffffbbfbfffbfffffbefffffefbefbffafffefeebbfffffffffefefbbffffbffbfebfefeffffffffffbefffefffffeffffffffffbfbfebfebfffbffaffbeffffeffbffefbffbffffffffffffffbfefefffffafffebffffefffffffeefbfffefeffbffaffffbffffefbfbffbfebffbffffffbffffffefbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment826901 : Bracket 826901 (13448547208,13448603331) → Bracket 827925 (13446206892,13446263080) := by
  have hm : (compositeMask 826901 1024 divisors)%2^1024 = 0xbffffbbfffffefbfefbfbeeffeffefbffbffbffbfffffeeffffbffffbeffeefffffffffbeffffffffbfbfefffffffeffafffeffffeffffffeffefffbbffefbeffffffeffffefffffbffffbfffbfbfefffffeffffbffffbbffeffffffffffffefffbbffaffffffffffbfffffbffffebfffbffeffeffffbffbbeffffbffbefffbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment827925 : Bracket 827925 (13446206892,13446263080) → Bracket 828949 (13443869867,13443926118) := by
  have hm : (compositeMask 827925 1024 divisors)%2^1024 = 0xfeffffbefffebfefeffbffbfffffeefbffaffeffbffffffefffbffbfeffffaefbffeefffffefbeffffffffefffbfeffffeffbfffffbeffffffffffffffffeffffbffffebfefffbbfbfeffefffffffffffffffffefffffffffbfffeffeffbffffffeffffffffebbfbfefefffffffbbfbfffbffefffebbfffebfffeffffffeffeb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment828949 : Bracket 828949 (13443869867,13443926118) → Bracket 829973 (13441665738,13441722051) := by
  have hm : (compositeMask 828949 1024 divisors)%2^1024 = 0xfbfffeffffffffffffffffbeffbfffebeffbffbebffffefffffffefffffeebaffefffefbffffffefffbaffbffeffefffffffffefffbfeffffbfbfefffffffefbeefffffffffffffbfffffffffffefffffffbffffffefffefbfffeffefefbffbfffefbfeffffbfbffffffaffbffeefffffefbeffffffffffeffefffffeffbffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment829973 : Bracket 829973 (13441665738,13441722051) → Bracket 830997 (13439108662,13439165041) := by
  have hm : (compositeMask 829973 1024 divisors)%2^1024 = 0xfefefffffeffffbfffbffbffbfbbffeffeffeffbefbfffffeffeffeffffffffaffeffbfffffefffeffffeffffbffffeffffefbbfbffbeffaffffffffeffbefffbeffffffebefffffbebfffffbbffffbbeffebfebfffafffefffbffbfeffffeeffffffffffbffeeffffeffbffbffefbffbfffffffffffbfefffffefffbfefbfbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106

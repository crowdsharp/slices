import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment799430 : Bracket 799430 (13516159890,13516214242) → Bracket 800454 (13513456684,13513511103) := by
  have hm : (compositeMask 799430 1024 divisors)%2^1024 = 0xfdf7ffffd7fdfdffffffffff7dffff77fffdffffddf7ffffffffdf7dff7f77ffffffffdff5fffdffdfdd77fffff7df7ffff77fffff7fffdffdf5ffdffff7ff7ffffff7ffffffdffff7ffdf7fff7ffff7fdf7ff7ffffffdf7ff5ffddffffffffffdffff77dfff77ff5f77ffffffff7ffff7fdfff7dfffdffff7d7fdffff7ff7ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment800454 : Bracket 800454 (13513456684,13513511103) → Bracket 801478 (13510689842,13510744334) := by
  have hm : (compositeMask 800454 1024 divisors)%2^1024 = 0xff7f7fffffffff5ffddfffffdfdfffff7f77dfffffff7f77ff7ffffffdfffffff7ffff7fdfdffffffffff7fdffffddfffffd7fff7fffff7fffdfddf5f7fff7dffdf7ffffffdfff7df7fffdf7ff7ffffffffffffff7fffdff7ffdfffd7fd7fffddfff7dff7f7ddfddfffffd7ffffdf7dfff7fff7f7fd77ff5ff7ff7ffdf77ffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment801478 : Bracket 801478 (13510689842,13510744334) → Bracket 802502 (13508432531,13508487083) := by
  have hm : (compositeMask 801478 1024 divisors)%2^1024 = 0xdffffffdfdff7ff7ffff7fffffffdfffffff7fffdfdffffffff7ffddffffff7ffffdffffffffff7d77ffddffdf7f75f7fffdfffffff7ffffffff7ddfdffdffff7fff7ffdff5fffffffffffffffdfffffdffff7f7fff7d7fffdfffffff7ffffff7fffff5f7fffdf7ffffffff7fdfff7ddffffffffd7ff7dffdfffff7ffdfffdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment802502 : Bracket 802502 (13508432531,13508487083) → Bracket 803526 (13505943080,13505997694) := by
  have hm : (compositeMask 802502 1024 divisors)%2^1024 = 0xfdf7ff77ffddffff7ff5d7fffff7fffdf77ffffffdffdfff7fdffdfffffdfff77fffdfff7fdffffdffff7fffdfffffff7ffffdffffff7dffffffd77ff7ffdfffffffffdfdff7fffdffff7ffff77ffffffff7fffffffffd7fffdffdf7ddf7fffdfdffff77f7ff7fffffffffdf7fd7dffffffff7df7f7dff7fffffffffdfdffdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment803526 : Bracket 803526 (13505943080,13505997694) → Bracket 804550 (13503524451,13503579129) := by
  have hm : (compositeMask 803526 1024 divisors)%2^1024 = 0xff7fffd7fdfff77ffff7fffff7dffffffff7fffffdffddffffff77f7ff77ffffffd7ffffdffffdffffffdfdf7dffdffff77ffffffdfdf7dfffdfff77ffdfffdffdfff7fdffff5ff7ffdfffffdffdf7fdfff77fffffdff7f7ffffffdf7fffffffffffffff7f7fd7ff7ffffffdffff7fdfdfffff7dffd7fffddfffffffff7fffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment804550 : Bracket 804550 (13503524451,13503579129) → Bracket 805574 (13500539128,13500593886) := by
  have hm : (compositeMask 804550 1024 divisors)%2^1024 = 0x7ffdfffff7dfdf7fdf5ffdfffdfdffdfffffff7fffdf7fff7ff7ffffffdf5dfff77ff7f7fdfddffff7f7fffddf7fffffdff7fffdf7fffffff7fd7fd7fff7f7df7fffff75dfdfffff7f7dfffffffffd7ff7fdf7ff7f77ff7ffff7fdfff77dffffdffffffffdf77dfdffffffff7df7f7ffffffff7fffffffdf5dffff7f77dffff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment805574 : Bracket 805574 (13500539128,13500593886) → Bracket 806598 (13498127572,13498182391) := by
  have hm : (compositeMask 805574 1024 divisors)%2^1024 = 0xffff5fffffff7dfffff7f7fdffffdfffdfff7dffffffffffffff7d7fd7dffffffff7ff7ffff7dfffff7d77fffff7ffff7fdffffff7fffdf7fff7f7fffddffffdffffffdfdff7f7ddf7d7fffdfffffdffffffff7ffff7ff7fdfff77dfdf7fdfffffffddfdff7fffffff7fff7ff7dffdfdfffdfffffffffffdf7ffffffffff7dff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment806598 : Bracket 806598 (13498127572,13498182391) → Bracket 807622 (13495819934,13495874812) := by
  have hm : (compositeMask 806598 1024 divisors)%2^1024 = 0xff7dffffffffdffdffffdfffdffd7fff5dfdf7fdffffffffdfdff5dffffddfdffffffff7ffffffffdffff7ffffdfdff7ffff77ffdf77df7ffffffdfffffdfdf7fff7f7df7dfffffffffffff7dffdfffff7fffffddf7ff7ff7ffdff7ffffffff7ffffffff7ffdf7fd7dfffff7fffff7fffdfffffffffffdfff7fffdfffffff7ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment807622 : Bracket 807622 (13495819934,13495874812) → Bracket 808646 (13493515582,13493570516) := by
  have hm : (compositeMask 807622 1024 divisors)%2^1024 = 0xff7fdfffffd77f7fdffffdf7ffffffdf7ffffffff7ffffdffff5ffff77fffdfdffff77d7fd7dffffffff5fffffffffdf7fffff7f7ff7dfffffdff7f7fff7dffffffffdfff7fff7fffffffffdffff5fffff7fffff7fffff7d7fdfdfffdf7ffffffd7ffffffffffff7f7ff7fdfffffff7f7fff5fffffdffff7fffffffffdff7f7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment808646 : Bracket 808646 (13493515582,13493570516) → Bracket 809670 (13491047727,13491102727) := by
  have hm : (compositeMask 808646 1024 divisors)%2^1024 = 0xffffffffff7fffffdfffdf5ff7dffffffffdf7ffdfffdfffffff7f7ddf7ffdfffdf5fffdf7fffd7fffdfffdfff7ff7fffff77f7fffddfdffff7fd7ff7ff77fffffdd7fffffffff7f7dfffffdffdff7fffdfffffff5ff7ffff77ffff7fffdffffffffffffdfff7fff7ffffffffff77ff7dffffddfdf7ff7ffffdf7ff5ffffffdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment809670 : Bracket 809670 (13491047727,13491102727) → Bracket 810694 (13488217150,13488272223) := by
  have hm : (compositeMask 809670 1024 divisors)%2^1024 = 0xfffffdffdf7fdfffffffffffffdd7fdffff7df5f7fff7ffdff7dfff7fff7ffdf7fdfdff7f7fd7fd7fdf7f77dfffffdffdffffff7ff7fdf7ffdfffdfff7fff5fffffffffd7ff7ffffff7fffdffdfdffdf77fffffdff7ffff7fd7ffffffffffff7ff7f7dffdfffff7fffffddf7df7fffd77fffdfdffdff5f77f7fdffdf7fffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment810694 : Bracket 810694 (13488217150,13488272223) → Bracket 811718 (13485823051,13485878185) := by
  have hm : (compositeMask 810694 1024 divisors)%2^1024 = 0xff7df7dfffffdfffd7ff7fdfdffdfffffdfffff7f7ffffffddfdff7f7fffff7ff7fff7ff7fffdfffffdfdffffffdfff7fffffffff7f7ff77ffdf7ff7fdfffffdfdf7fdffdfdf7fdffffddfffffdffff7ffdffffffd7fffffffffff7fff7df7ff7f7fffdff7dfff7ff7fdffff7ffdfffffff7fffdfffff7df7ffff7fffffffff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment811718 : Bracket 811718 (13485823051,13485878185) → Bracket 812742 (13483166770,13483221972) := by
  have hm : (compositeMask 811718 1024 divisors)%2^1024 = 0xffdfff7dff5ff7f7fdfffffff5f7dffffffd7fdffffffffffffffdfdfffd7fdfff77dfffffdffdfffffff7f7df7fffddf5df7fffffff7fd7fff7ffdff7f7fff7ff7f7ffffdfddf7dfffffff7f7ffffff7ffff7fffff7ddfff7ffffdfff7dff7ffff77fffff5ffdfffff7fffdfdff7fffffffffdffffdfffff7dfdf77dffff7ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment812742 : Bracket 812742 (13483166770,13483221972) → Bracket 813766 (13480978494,13481033753) := by
  have hm : (compositeMask 812742 1024 divisors)%2^1024 = 0xffff7ffffff7ffdff7ffff7ffffffdfffffdff7ff7fffdf7fffdffff7ff7fffdfddf7fffffffffffdfffdfdffff7fffdf7fdf7fffdfffffffdff5ffddf7f7fffdfffffdf77f7ddfffffffdff7fffff7ff7ffdff7d7dfffff7ff7f7fffdf77ffffffffff7dfffffdffff7ffffffffffff7ff7f7fffffffffdfffffffffff5ffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment813766 : Bracket 813766 (13480978494,13481033753) → Bracket 814790 (13478395977,13478451305) := by
  have hm : (compositeMask 813766 1024 divisors)%2^1024 = 0x7dffdfdfffdf7fffff7fffdffdffffffffffdff5fffff7d7ffffd7fffdfffdf7dfffffff7f7fff7f7ffffdfffffdffffddf7ff5ffdfffffff7fdffff7ffffffdffffffffd77fffff5ffdf7fdffdfffffffdff5fffffff7fff7ff5d7ff7dffdffdf7ddf7dffffdff7ffffffdfffffdfff7ffffdfdfffdfff77ff7dfff7ffffffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment814790 : Bracket 814790 (13478395977,13478451305) → Bracket 815814 (13476048611,13476103996) := by
  have hm : (compositeMask 814790 1024 divisors)%2^1024 = 0xf7fffffffffffffffffff7fff7ffff7df7fd7dff7fffffdd7ffffdffdffff7fffffddf7dfdffff7fdffffdffdf7ffffdfff75ff7ff7ffffffffdff7f7fff7fffffdffdf7ff77dffffdfffff7ff7fffff7ffdff7f7fffdffffffffffffffdff7dfff77ffffffffdffffffffff7dd7fdfffffd7ff7dff7ffdffff7ff7dfffffdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106

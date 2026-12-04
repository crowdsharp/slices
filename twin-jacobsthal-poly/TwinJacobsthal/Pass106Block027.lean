import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment599184 : Bracket 599184 (14107783714,14107825257) → Bracket 599721 (14105759928,14105801508) := by
  have hm : (compositeMask 599184 537 divisors)%2^537 = 0x17dffd7dffdffff7dffffffdf7ff7f7df7ffffffdff7ffdffff7dfffff7ff5fffffffffffdff7df7f7ff77ff7ff7dffdffffdffdf7ffffdfdfffff7f7ff7fffdfffff7f := by decide +kernel
  apply segment_sound_trim (width:=537) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment599721 : Bracket 599721 (14105759928,14105801508) → Bracket 599722 (14105759928,14105801508) := by
  have hm : (compositeMask 599721 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment599722 : Bracket 599722 (14105759928,14105801508) → Bracket 600746 (14102235362,14102277005) := by
  have hm : (compositeMask 599722 1024 divisors)%2^1024 = 0xffffdfffffd77f7fff7ffdffff7fdfdfffff7fffff7f7ff7ffffff7ff7ffffffdffff7dffd7fff7ff7ffdd7ffffffddf5fffff7fffd7ddfff77dfff7ffffdf5f7ff77ffdffffffff5ffffffffffffff7f7fdffff5ffff7fdfffffffdffdf7fdfffffdffff5f7dffffffdfdfffff7ff7ffdffdffffffdffffddffffdffff7ffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment600746 : Bracket 600746 (14102235362,14102277005) → Bracket 601770 (14098717451,14098759158) := by
  have hm : (compositeMask 600746 1024 divisors)%2^1024 = 0xfddfddfffffff7ffff7fdffff7fffdffffdfffffdfffd7ffffffffffd7fffffffdffffdfffffff7dffdfffdffdfff7fffdfffff7fffdf7ffdf77ff7dfdfffdfdffdf7fdffdffdf7f75fffffffffdffffdffffffff7ffdffdf7fffdd7dff7ffffffffddf7ff5ff5fffdfffffffff77d77ffff7fff7f7ddfffffffdfffffffffdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment601770 : Bracket 601770 (14098717451,14098759158) → Bracket 602794 (14094738468,14094780251) := by
  have hm : (compositeMask 601770 1024 divisors)%2^1024 = 0xfffdf7ffdf7fdfff7ff75fffff5ff7ffffffdfdffdf7fffdf77fffffffffdfdfffff7f7ff7ff7fd7fff7f7ffffdffffdff7fffdf7fffffdff7f7ff77d7ff7fffdff5ff7fffff7df7ffff77fffdffffff7fd77fffffdffdf7dd7fffff7fdfdf77fffffffffff7ff7f7ff7dfffffffffdf7f7dff7fffff7fffdfddf7df7ffffffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment602794 : Bracket 602794 (14094738468,14094780251) → Bracket 603818 (14091374670,14091416516) := by
  have hm : (compositeMask 602794 1024 divisors)%2^1024 = 0x7fffff5ff7ff7f7ff7fdfdffdfffffff7fdffdffffff7fffdff7dfffffffff7df77ff7ff7d7fffdfffdffffdff7ffdffdfffffff7fd7fffffffff7ffffffdfdffffffdffffff7ffffffdff7f7dffdffff7fffff7fff5ffffffd7fdfff7ffffffdfffffdff5ffdfffdf7dffffddffff7ffff7fffddfff7dffffffdfdff7ffff7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment603818 : Bracket 603818 (14091374670,14091416516) → Bracket 604842 (14087551059,14087592975) := by
  have hm : (compositeMask 603818 1024 divisors)%2^1024 = 0xf7f7ddfdff7ffdf7ffffdf7ffff75fffdffd7ffffffff7fd7ffffffdf77dfff7fdffffdffdffff7ff7ffffffff77ffffffff7f7dfffdfff7fffdff7f7ff7ddffffdf77fffdfff7fffdff7df7ffdffffffff7fffdffffffffffffffffffffffff77df7fffffdffff7df7ff7fffffffff5ff7dfdd77df5f7ff7ffffdf5dfff7ff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment604842 : Bracket 604842 (14087551059,14087592975) → Bracket 605866 (14084200202,14084242175) := by
  have hm : (compositeMask 604842 1024 divisors)%2^1024 = 0xf7ff7ff7ffffff7ffff7fdffffffffffffffdffdffffdfffffffffff5ff7ff7f7dd77ffff7ffffdfdff5fffff7df7ffff7dffffffdfffffff5ff7f7fffff7ffffdfff77dfff7fffffffffff77f7fd77ff7ffffffdfff77dffffdfffffdf77fffffffffd7fffdffdfffd7ff7ff7fffff7fff7f7fdfdfffffdfffffdfffdf5ffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment605866 : Bracket 605866 (14084200202,14084242175) → Bracket 606890 (14080669972,14080712011) := by
  have hm : (compositeMask 605866 1024 divisors)%2^1024 = 0xffffffdf7fdfdf77fffdffffdffffffff7ffdf75ff7fffffffffff7ffdf77dffffffffdffff5f7ff7fdffffdffdf7fffdf77ffffffffff7dff7ffff7ffffffddfffffffff7fffdff5ff5fffffffffffddf7fffdffffffffff7f7fffffffffdff7f7ffffdfdd7fffdff7f77d7ff7fffff7dff7fffff7dfff7ff7ff7fff7dfdf7d := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment606890 : Bracket 606890 (14080669972,14080712011) → Bracket 607914 (14077053734,14077095844) := by
  have hm : (compositeMask 606890 1024 divisors)%2^1024 = 0xf7ffff7dfffff7fffdf7ffddf7ffffffffff7ffffff7ffdd7fffdf7fff7ff5fffffffffdfdffffffffdff7fffff7fffdfff7fffff7ffffdfffffffffffd77ffffffffffffdf7f7fd7dffdff5d7fffffffff7f77ffffffdf7ffdffff7fffdf75dffff5ffff7ff75ff7ffddfff7df7ffffffdd77fffffddf5fffdfffffdf7ffdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment607914 : Bracket 607914 (14077053734,14077095844) → Bracket 608938 (14073352240,14073394422) := by
  have hm : (compositeMask 607914 1024 divisors)%2^1024 = 0xffffffffdd7fdfff7fdf7dfdffdffdfffffff7ffffdfdff7df7ffffffff7f7fff7f7fdf7ffff7ffffd7fff5ff7ffffffffffffdf5fffff7ffdffdffdffffffd7dffdff7f77dffd7fd7fdfdffffffffdd7fffff77fffffffffffff7dfffdfff7fff7ffdfffd7df7fffdff5fffffffffffff77fffdffff5fffffdf7fdffdf5ff7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment608938 : Bracket 608938 (14073352240,14073394422) → Bracket 609962 (14069519323,14069561578) := by
  have hm : (compositeMask 608938 1024 divisors)%2^1024 = 0xffffffff7dff5dffffdff7fffdfffffffff7ff7dfffff5fffff7dfdffffffff7f7fffdff7fffffff7ffffd77df5f77fffdfffffff7f7dff7f7dfffdffffff7fffdf7fff7ffddf7dffdf7ff5fffff7fffff7dffff7df7f7fff7ff7f7df7ff7fdffffdf7fdfff7dfffffff7df7ffffdfddffffddffffffffffdff5ff7fffff7df7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment609962 : Bracket 609962 (14069519323,14069561578) → Bracket 610986 (14066016919,14066059235) := by
  have hm : (compositeMask 609962 1024 divisors)%2^1024 = 0xffff7ff7fffff7ff5f7ffffdffd7fdffff5df7f7df7fff7ffdd7fffdfffff5f7ff7fffddffff7ffdf7fdffdf7ffdffffffffddffdfdf7fd7fffdfffff7fffffff7ff7fdfdff7ff7f7fffdffffffffffffdfddffffff7ff7fdfdffffffdfff7fd7fffdf7dfffffdf7fffffffdffffffffff7fffdfffffffdffffffff7d7fdffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment610986 : Bracket 610986 (14066016919,14066059235) → Bracket 612010 (14062705015,14062747395) := by
  have hm : (compositeMask 610986 1024 divisors)%2^1024 = 0xffdf7fff7f7ff75ffdffdf7fffdfffdfdf7fffffffd77dfffffd7fdfffffffff7fffff7ffffdfff7ffffdfff7fff7ffff7fffdfffdffffff77d7dffdffffffff7ffdfffdfdf77f7ffffdfdffff77fffffffffffff7fdffffff77ffdfffdf7ffffffffff7dffff7fffffffffdff7dffff5ff7ffff7fd7ff7fffff7dfffdffff7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment612010 : Bracket 612010 (14062705015,14062747395) → Bracket 613034 (14059077799,14059120247) := by
  have hm : (compositeMask 612010 1024 divisors)%2^1024 = 0xfffff75fffffff7ddffffdffff7dffffffff7ff7f7fff7df7fffdf7d7ff7dffffffdffdfff7fdfdf7fffffffdfdfffff7df7fffff5fffff7dfffffff7fffffffffdfff7fff7fffffffffdfffffffdf7fffdf75fffff7f7fdffd7fdf7ffffffffddfffffff7df7fffff7ff7f77ffff7ff77ffff75fffffdffddf7ff7d77ffdffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment613034 : Bracket 613034 (14059077799,14059120247) → Bracket 614058 (14055503444,14055545959) := by
  have hm : (compositeMask 613034 1024 divisors)%2^1024 = 0xfdff7fffffffffdf7ff7ff5ff7ffffffffffffdfff7dfffff7ff7f7ff7ff77dffffffffffddffdf7f7fffffffdffffff7df7fdfff77fffff5ff7ffff77ffdff7fffffdfffdfdf7ffffd7dffddf5ffdf7fffffffff7ffddf7ffff7fffffffff7f7fdffdfff7ddffd7fdf7ffdff7f77f7dff7ff7fffffffffd7ffffffff7ff7fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106

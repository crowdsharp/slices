import Pass101.Data

namespace Subcubic.Pass101.Mod30030
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem part768 : RangeOK 768 776 := by
  apply checked
  decide +kernel

private theorem part776 : RangeOK 776 784 := by
  apply checked
  decide +kernel

private theorem part784 : RangeOK 784 792 := by
  apply checked
  decide +kernel

private theorem part792 : RangeOK 792 800 := by
  apply checked
  decide +kernel

private theorem part800 : RangeOK 800 808 := by
  apply checked
  decide +kernel

private theorem part808 : RangeOK 808 816 := by
  apply checked
  decide +kernel

private theorem part816 : RangeOK 816 824 := by
  apply checked
  decide +kernel

private theorem part824 : RangeOK 824 832 := by
  apply checked
  decide +kernel

private theorem part832 : RangeOK 832 840 := by
  apply checked
  decide +kernel

private theorem part840 : RangeOK 840 848 := by
  apply checked
  decide +kernel

private theorem part848 : RangeOK 848 856 := by
  apply checked
  decide +kernel

private theorem part856 : RangeOK 856 864 := by
  apply checked
  decide +kernel

private theorem part864 : RangeOK 864 872 := by
  apply checked
  decide +kernel

private theorem part872 : RangeOK 872 880 := by
  apply checked
  decide +kernel

private theorem part880 : RangeOK 880 888 := by
  apply checked
  decide +kernel

private theorem part888 : RangeOK 888 896 := by
  apply checked
  decide +kernel

private theorem part896 : RangeOK 896 904 := by
  apply checked
  decide +kernel

private theorem part904 : RangeOK 904 912 := by
  apply checked
  decide +kernel

private theorem part912 : RangeOK 912 920 := by
  apply checked
  decide +kernel

private theorem part920 : RangeOK 920 928 := by
  apply checked
  decide +kernel

private theorem part928 : RangeOK 928 936 := by
  apply checked
  decide +kernel

private theorem part936 : RangeOK 936 944 := by
  apply checked
  decide +kernel

private theorem part944 : RangeOK 944 952 := by
  apply checked
  decide +kernel

private theorem part952 : RangeOK 952 960 := by
  apply checked
  decide +kernel

theorem block4 : RangeOK 768 960 :=
  (join (join (join (join part768 (join part776 part784)) (join part792 (join part800 part808))) (join (join part816 (join part824 part832)) (join part840 (join part848 part856)))) (join (join (join part864 (join part872 part880)) (join part888 (join part896 part904))) (join (join part912 (join part920 part928)) (join part936 (join part944 part952)))))

end Subcubic.Pass101.Mod30030

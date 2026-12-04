import Pass101.Data

namespace Subcubic.Pass101.Mod30030
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem part576 : RangeOK 576 584 := by
  apply checked
  decide +kernel

private theorem part584 : RangeOK 584 592 := by
  apply checked
  decide +kernel

private theorem part592 : RangeOK 592 600 := by
  apply checked
  decide +kernel

private theorem part600 : RangeOK 600 608 := by
  apply checked
  decide +kernel

private theorem part608 : RangeOK 608 616 := by
  apply checked
  decide +kernel

private theorem part616 : RangeOK 616 624 := by
  apply checked
  decide +kernel

private theorem part624 : RangeOK 624 632 := by
  apply checked
  decide +kernel

private theorem part632 : RangeOK 632 640 := by
  apply checked
  decide +kernel

private theorem part640 : RangeOK 640 648 := by
  apply checked
  decide +kernel

private theorem part648 : RangeOK 648 656 := by
  apply checked
  decide +kernel

private theorem part656 : RangeOK 656 664 := by
  apply checked
  decide +kernel

private theorem part664 : RangeOK 664 672 := by
  apply checked
  decide +kernel

private theorem part672 : RangeOK 672 680 := by
  apply checked
  decide +kernel

private theorem part680 : RangeOK 680 688 := by
  apply checked
  decide +kernel

private theorem part688 : RangeOK 688 696 := by
  apply checked
  decide +kernel

private theorem part696 : RangeOK 696 704 := by
  apply checked
  decide +kernel

private theorem part704 : RangeOK 704 712 := by
  apply checked
  decide +kernel

private theorem part712 : RangeOK 712 720 := by
  apply checked
  decide +kernel

private theorem part720 : RangeOK 720 728 := by
  apply checked
  decide +kernel

private theorem part728 : RangeOK 728 736 := by
  apply checked
  decide +kernel

private theorem part736 : RangeOK 736 744 := by
  apply checked
  decide +kernel

private theorem part744 : RangeOK 744 752 := by
  apply checked
  decide +kernel

private theorem part752 : RangeOK 752 760 := by
  apply checked
  decide +kernel

private theorem part760 : RangeOK 760 768 := by
  apply checked
  decide +kernel

theorem block3 : RangeOK 576 768 :=
  (join (join (join (join part576 (join part584 part592)) (join part600 (join part608 part616))) (join (join part624 (join part632 part640)) (join part648 (join part656 part664)))) (join (join (join part672 (join part680 part688)) (join part696 (join part704 part712))) (join (join part720 (join part728 part736)) (join part744 (join part752 part760)))))

end Subcubic.Pass101.Mod30030

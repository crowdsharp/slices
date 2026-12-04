import Pass69Join

namespace TwinBrunSieve.Certificate69
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem checkedCredit_1_25 : blockSum checkedCredit 1 25 = 413482550 := by decide +kernel
private theorem checkedCredit_26_25 : blockSum checkedCredit 26 25 = 89702756 := by decide +kernel
private theorem checkedCredit_1_50 : blockSum checkedCredit 1 50 = 503185306 := 
  joinBlocks checkedCredit 1 26 25 25 50 413482550 89702756 503185306 rfl rfl rfl checkedCredit_1_25 checkedCredit_26_25
private theorem checkedCredit_51_25 : blockSum checkedCredit 51 25 = 68276463 := by decide +kernel
private theorem checkedCredit_76_25 : blockSum checkedCredit 76 25 = 62117391 := by decide +kernel
private theorem checkedCredit_51_50 : blockSum checkedCredit 51 50 = 130393854 := 
  joinBlocks checkedCredit 51 76 25 25 50 68276463 62117391 130393854 rfl rfl rfl checkedCredit_51_25 checkedCredit_76_25
private theorem checkedCredit_1_100 : blockSum checkedCredit 1 100 = 633579160 := 
  joinBlocks checkedCredit 1 51 50 50 100 503185306 130393854 633579160 rfl rfl rfl checkedCredit_1_50 checkedCredit_51_50
private theorem checkedCredit_101_25 : blockSum checkedCredit 101 25 = 31159829 := by decide +kernel
private theorem checkedCredit_126_25 : blockSum checkedCredit 126 25 = 30969634 := by decide +kernel
private theorem checkedCredit_101_50 : blockSum checkedCredit 101 50 = 62129463 := 
  joinBlocks checkedCredit 101 126 25 25 50 31159829 30969634 62129463 rfl rfl rfl checkedCredit_101_25 checkedCredit_126_25
private theorem checkedCredit_151_25 : blockSum checkedCredit 151 25 = 21479040 := by decide +kernel
private theorem checkedCredit_176_25 : blockSum checkedCredit 176 25 = 19277217 := by decide +kernel
private theorem checkedCredit_151_50 : blockSum checkedCredit 151 50 = 40756257 := 
  joinBlocks checkedCredit 151 176 25 25 50 21479040 19277217 40756257 rfl rfl rfl checkedCredit_151_25 checkedCredit_176_25
private theorem checkedCredit_101_100 : blockSum checkedCredit 101 100 = 102885720 := 
  joinBlocks checkedCredit 101 151 50 50 100 62129463 40756257 102885720 rfl rfl rfl checkedCredit_101_50 checkedCredit_151_50
theorem checkedCredit_1_200 : blockSum checkedCredit 1 200 = 736464880 := 
  joinBlocks checkedCredit 1 101 100 100 200 633579160 102885720 736464880 rfl rfl rfl checkedCredit_1_100 checkedCredit_101_100
private theorem trialTwin_1_25 : blockSum trialTwin 1 25 = 4 := by decide +kernel
private theorem trialTwin_26_25 : blockSum trialTwin 26 25 = 2 := by decide +kernel
private theorem trialTwin_1_50 : blockSum trialTwin 1 50 = 6 := 
  joinBlocks trialTwin 1 26 25 25 50 4 2 6 rfl rfl rfl trialTwin_1_25 trialTwin_26_25
private theorem trialTwin_51_25 : blockSum trialTwin 51 25 = 2 := by decide +kernel
private theorem trialTwin_76_25 : blockSum trialTwin 76 25 = 0 := by decide +kernel
private theorem trialTwin_51_50 : blockSum trialTwin 51 50 = 2 := 
  joinBlocks trialTwin 51 76 25 25 50 2 0 2 rfl rfl rfl trialTwin_51_25 trialTwin_76_25
private theorem trialTwin_1_100 : blockSum trialTwin 1 100 = 8 := 
  joinBlocks trialTwin 1 51 50 50 100 6 2 8 rfl rfl rfl trialTwin_1_50 trialTwin_51_50
private theorem trialTwin_101_25 : blockSum trialTwin 101 25 = 2 := by decide +kernel
private theorem trialTwin_126_25 : blockSum trialTwin 126 25 = 2 := by decide +kernel
private theorem trialTwin_101_50 : blockSum trialTwin 101 50 = 4 := 
  joinBlocks trialTwin 101 126 25 25 50 2 2 4 rfl rfl rfl trialTwin_101_25 trialTwin_126_25
private theorem trialTwin_151_25 : blockSum trialTwin 151 25 = 0 := by decide +kernel
private theorem trialTwin_176_25 : blockSum trialTwin 176 25 = 3 := by decide +kernel
private theorem trialTwin_151_50 : blockSum trialTwin 151 50 = 3 := 
  joinBlocks trialTwin 151 176 25 25 50 0 3 3 rfl rfl rfl trialTwin_151_25 trialTwin_176_25
private theorem trialTwin_101_100 : blockSum trialTwin 101 100 = 7 := 
  joinBlocks trialTwin 101 151 50 50 100 4 3 7 rfl rfl rfl trialTwin_101_50 trialTwin_151_50
theorem trialTwin_1_200 : blockSum trialTwin 1 200 = 15 := 
  joinBlocks trialTwin 1 101 100 100 200 8 7 15 rfl rfl rfl trialTwin_1_100 trialTwin_101_100
end TwinBrunSieve.Certificate69

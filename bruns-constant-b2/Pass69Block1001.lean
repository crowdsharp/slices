import Pass69Join

namespace TwinBrunSieve.Certificate69
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem checkedCredit_1001_25 : blockSum checkedCredit 1001 25 = 7658640 := by decide +kernel
private theorem checkedCredit_1026_25 : blockSum checkedCredit 1026 25 = 5741336 := by decide +kernel
private theorem checkedCredit_1001_50 : blockSum checkedCredit 1001 50 = 13399976 := 
  joinBlocks checkedCredit 1001 1026 25 25 50 7658640 5741336 13399976 rfl rfl rfl checkedCredit_1001_25 checkedCredit_1026_25
private theorem checkedCredit_1051_25 : blockSum checkedCredit 1051 25 = 4064316 := by decide +kernel
private theorem checkedCredit_1076_25 : blockSum checkedCredit 1076 25 = 5702898 := by decide +kernel
private theorem checkedCredit_1051_50 : blockSum checkedCredit 1051 50 = 9767214 := 
  joinBlocks checkedCredit 1051 1076 25 25 50 4064316 5702898 9767214 rfl rfl rfl checkedCredit_1051_25 checkedCredit_1076_25
private theorem checkedCredit_1001_100 : blockSum checkedCredit 1001 100 = 23167190 := 
  joinBlocks checkedCredit 1001 1051 50 50 100 13399976 9767214 23167190 rfl rfl rfl checkedCredit_1001_50 checkedCredit_1051_50
private theorem checkedCredit_1101_25 : blockSum checkedCredit 1101 25 = 5469305 := by decide +kernel
private theorem checkedCredit_1126_25 : blockSum checkedCredit 1126 25 = 4455195 := by decide +kernel
private theorem checkedCredit_1101_50 : blockSum checkedCredit 1101 50 = 9924500 := 
  joinBlocks checkedCredit 1101 1126 25 25 50 5469305 4455195 9924500 rfl rfl rfl checkedCredit_1101_25 checkedCredit_1126_25
private theorem checkedCredit_1151_25 : blockSum checkedCredit 1151 25 = 3692902 := by decide +kernel
private theorem checkedCredit_1176_25 : blockSum checkedCredit 1176 25 = 3284534 := by decide +kernel
private theorem checkedCredit_1151_50 : blockSum checkedCredit 1151 50 = 6977436 := 
  joinBlocks checkedCredit 1151 1176 25 25 50 3692902 3284534 6977436 rfl rfl rfl checkedCredit_1151_25 checkedCredit_1176_25
private theorem checkedCredit_1101_100 : blockSum checkedCredit 1101 100 = 16901936 := 
  joinBlocks checkedCredit 1101 1151 50 50 100 9924500 6977436 16901936 rfl rfl rfl checkedCredit_1101_50 checkedCredit_1151_50
theorem checkedCredit_1001_200 : blockSum checkedCredit 1001 200 = 40069126 := 
  joinBlocks checkedCredit 1001 1101 100 100 200 23167190 16901936 40069126 rfl rfl rfl checkedCredit_1001_100 checkedCredit_1101_100
private theorem trialTwin_1001_25 : blockSum trialTwin 1001 25 = 1 := by decide +kernel
private theorem trialTwin_1026_25 : blockSum trialTwin 1026 25 = 2 := by decide +kernel
private theorem trialTwin_1001_50 : blockSum trialTwin 1001 50 = 3 := 
  joinBlocks trialTwin 1001 1026 25 25 50 1 2 3 rfl rfl rfl trialTwin_1001_25 trialTwin_1026_25
private theorem trialTwin_1051_25 : blockSum trialTwin 1051 25 = 1 := by decide +kernel
private theorem trialTwin_1076_25 : blockSum trialTwin 1076 25 = 1 := by decide +kernel
private theorem trialTwin_1051_50 : blockSum trialTwin 1051 50 = 2 := 
  joinBlocks trialTwin 1051 1076 25 25 50 1 1 2 rfl rfl rfl trialTwin_1051_25 trialTwin_1076_25
private theorem trialTwin_1001_100 : blockSum trialTwin 1001 100 = 5 := 
  joinBlocks trialTwin 1001 1051 50 50 100 3 2 5 rfl rfl rfl trialTwin_1001_50 trialTwin_1051_50
private theorem trialTwin_1101_25 : blockSum trialTwin 1101 25 = 0 := by decide +kernel
private theorem trialTwin_1126_25 : blockSum trialTwin 1126 25 = 0 := by decide +kernel
private theorem trialTwin_1101_50 : blockSum trialTwin 1101 50 = 0 := 
  joinBlocks trialTwin 1101 1126 25 25 50 0 0 0 rfl rfl rfl trialTwin_1101_25 trialTwin_1126_25
private theorem trialTwin_1151_25 : blockSum trialTwin 1151 25 = 1 := by decide +kernel
private theorem trialTwin_1176_25 : blockSum trialTwin 1176 25 = 0 := by decide +kernel
private theorem trialTwin_1151_50 : blockSum trialTwin 1151 50 = 1 := 
  joinBlocks trialTwin 1151 1176 25 25 50 1 0 1 rfl rfl rfl trialTwin_1151_25 trialTwin_1176_25
private theorem trialTwin_1101_100 : blockSum trialTwin 1101 100 = 1 := 
  joinBlocks trialTwin 1101 1151 50 50 100 0 1 1 rfl rfl rfl trialTwin_1101_50 trialTwin_1151_50
theorem trialTwin_1001_200 : blockSum trialTwin 1001 200 = 6 := 
  joinBlocks trialTwin 1001 1101 100 100 200 5 1 6 rfl rfl rfl trialTwin_1001_100 trialTwin_1101_100
end TwinBrunSieve.Certificate69

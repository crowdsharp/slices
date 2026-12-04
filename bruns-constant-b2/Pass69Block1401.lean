import Pass69Join

namespace TwinBrunSieve.Certificate69
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem checkedCredit_1401_25 : blockSum checkedCredit 1401 25 = 3178060 := by decide +kernel
private theorem checkedCredit_1426_25 : blockSum checkedCredit 1426 25 = 3436139 := by decide +kernel
private theorem checkedCredit_1401_50 : blockSum checkedCredit 1401 50 = 6614199 := 
  joinBlocks checkedCredit 1401 1426 25 25 50 3178060 3436139 6614199 rfl rfl rfl checkedCredit_1401_25 checkedCredit_1426_25
private theorem checkedCredit_1451_25 : blockSum checkedCredit 1451 25 = 3828493 := by decide +kernel
private theorem checkedCredit_1476_25 : blockSum checkedCredit 1476 25 = 3336942 := by decide +kernel
private theorem checkedCredit_1451_50 : blockSum checkedCredit 1451 50 = 7165435 := 
  joinBlocks checkedCredit 1451 1476 25 25 50 3828493 3336942 7165435 rfl rfl rfl checkedCredit_1451_25 checkedCredit_1476_25
private theorem checkedCredit_1401_100 : blockSum checkedCredit 1401 100 = 13779634 := 
  joinBlocks checkedCredit 1401 1451 50 50 100 6614199 7165435 13779634 rfl rfl rfl checkedCredit_1401_50 checkedCredit_1451_50
private theorem checkedCredit_1501_25 : blockSum checkedCredit 1501 25 = 3981970 := by decide +kernel
private theorem checkedCredit_1526_25 : blockSum checkedCredit 1526 25 = 3843365 := by decide +kernel
private theorem checkedCredit_1501_50 : blockSum checkedCredit 1501 50 = 7825335 := 
  joinBlocks checkedCredit 1501 1526 25 25 50 3981970 3843365 7825335 rfl rfl rfl checkedCredit_1501_25 checkedCredit_1526_25
private theorem checkedCredit_1551_25 : blockSum checkedCredit 1551 25 = 2463558 := by decide +kernel
private theorem checkedCredit_1576_25 : blockSum checkedCredit 1576 25 = 4006425 := by decide +kernel
private theorem checkedCredit_1551_50 : blockSum checkedCredit 1551 50 = 6469983 := 
  joinBlocks checkedCredit 1551 1576 25 25 50 2463558 4006425 6469983 rfl rfl rfl checkedCredit_1551_25 checkedCredit_1576_25
private theorem checkedCredit_1501_100 : blockSum checkedCredit 1501 100 = 14295318 := 
  joinBlocks checkedCredit 1501 1551 50 50 100 7825335 6469983 14295318 rfl rfl rfl checkedCredit_1501_50 checkedCredit_1551_50
theorem checkedCredit_1401_200 : blockSum checkedCredit 1401 200 = 28074952 := 
  joinBlocks checkedCredit 1401 1501 100 100 200 13779634 14295318 28074952 rfl rfl rfl checkedCredit_1401_100 checkedCredit_1501_100
private theorem trialTwin_1401_25 : blockSum trialTwin 1401 25 = 0 := by decide +kernel
private theorem trialTwin_1426_25 : blockSum trialTwin 1426 25 = 1 := by decide +kernel
private theorem trialTwin_1401_50 : blockSum trialTwin 1401 50 = 1 := 
  joinBlocks trialTwin 1401 1426 25 25 50 0 1 1 rfl rfl rfl trialTwin_1401_25 trialTwin_1426_25
private theorem trialTwin_1451_25 : blockSum trialTwin 1451 25 = 1 := by decide +kernel
private theorem trialTwin_1476_25 : blockSum trialTwin 1476 25 = 2 := by decide +kernel
private theorem trialTwin_1451_50 : blockSum trialTwin 1451 50 = 3 := 
  joinBlocks trialTwin 1451 1476 25 25 50 1 2 3 rfl rfl rfl trialTwin_1451_25 trialTwin_1476_25
private theorem trialTwin_1401_100 : blockSum trialTwin 1401 100 = 4 := 
  joinBlocks trialTwin 1401 1451 50 50 100 1 3 4 rfl rfl rfl trialTwin_1401_50 trialTwin_1451_50
private theorem trialTwin_1501_25 : blockSum trialTwin 1501 25 = 0 := by decide +kernel
private theorem trialTwin_1526_25 : blockSum trialTwin 1526 25 = 0 := by decide +kernel
private theorem trialTwin_1501_50 : blockSum trialTwin 1501 50 = 0 := 
  joinBlocks trialTwin 1501 1526 25 25 50 0 0 0 rfl rfl rfl trialTwin_1501_25 trialTwin_1526_25
private theorem trialTwin_1551_25 : blockSum trialTwin 1551 25 = 0 := by decide +kernel
private theorem trialTwin_1576_25 : blockSum trialTwin 1576 25 = 0 := by decide +kernel
private theorem trialTwin_1551_50 : blockSum trialTwin 1551 50 = 0 := 
  joinBlocks trialTwin 1551 1576 25 25 50 0 0 0 rfl rfl rfl trialTwin_1551_25 trialTwin_1576_25
private theorem trialTwin_1501_100 : blockSum trialTwin 1501 100 = 0 := 
  joinBlocks trialTwin 1501 1551 50 50 100 0 0 0 rfl rfl rfl trialTwin_1501_50 trialTwin_1551_50
theorem trialTwin_1401_200 : blockSum trialTwin 1401 200 = 4 := 
  joinBlocks trialTwin 1401 1501 100 100 200 4 0 4 rfl rfl rfl trialTwin_1401_100 trialTwin_1501_100
end TwinBrunSieve.Certificate69

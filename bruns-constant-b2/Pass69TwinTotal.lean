import Pass69Join
import Pass69Block0001
import Pass69Block0201
import Pass69Block0401
import Pass69Block0601
import Pass69Block0801
import Pass69Block1001
import Pass69Block1201
import Pass69Block1401
import Pass69Block1601
import Pass69Block1801

namespace TwinBrunSieve.Certificate69
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem trialTwinPrefix400 : blockSum trialTwin 1 400 = 21 :=
  joinBlocks trialTwin 1 201 200 200 400 15 6 21 rfl rfl rfl trialTwin_1_200 trialTwin_201_200
private theorem trialTwinPrefix600 : blockSum trialTwin 1 600 = 27 :=
  joinBlocks trialTwin 1 401 400 200 600 21 6 27 rfl rfl rfl trialTwinPrefix400 trialTwin_401_200
private theorem trialTwinPrefix800 : blockSum trialTwin 1 800 = 30 :=
  joinBlocks trialTwin 1 601 600 200 800 27 3 30 rfl rfl rfl trialTwinPrefix600 trialTwin_601_200
private theorem trialTwinPrefix1000 : blockSum trialTwin 1 1000 = 35 :=
  joinBlocks trialTwin 1 801 800 200 1000 30 5 35 rfl rfl rfl trialTwinPrefix800 trialTwin_801_200
private theorem trialTwinPrefix1200 : blockSum trialTwin 1 1200 = 41 :=
  joinBlocks trialTwin 1 1001 1000 200 1200 35 6 41 rfl rfl rfl trialTwinPrefix1000 trialTwin_1001_200
private theorem trialTwinPrefix1400 : blockSum trialTwin 1 1400 = 46 :=
  joinBlocks trialTwin 1 1201 1200 200 1400 41 5 46 rfl rfl rfl trialTwinPrefix1200 trialTwin_1201_200
private theorem trialTwinPrefix1600 : blockSum trialTwin 1 1600 = 50 :=
  joinBlocks trialTwin 1 1401 1400 200 1600 46 4 50 rfl rfl rfl trialTwinPrefix1400 trialTwin_1401_200
private theorem trialTwinPrefix1800 : blockSum trialTwin 1 1800 = 56 :=
  joinBlocks trialTwin 1 1601 1600 200 1800 50 6 56 rfl rfl rfl trialTwinPrefix1600 trialTwin_1601_200
private theorem trialTwinPrefix2000 : blockSum trialTwin 1 2000 = 61 :=
  joinBlocks trialTwin 1 1801 1800 200 2000 56 5 61 rfl rfl rfl trialTwinPrefix1800 trialTwin_1801_200
theorem trialTwin_total : blockSum trialTwin 1 2000 = 61 := trialTwinPrefix2000
end TwinBrunSieve.Certificate69

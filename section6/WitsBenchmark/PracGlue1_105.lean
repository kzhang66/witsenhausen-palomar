/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_105_F
public import WitsBenchmark.PracSlice1_106_F
public import WitsBenchmark.PracSlice1_107_F
public import WitsBenchmark.PracSlice1_108_F
public import WitsBenchmark.PracSlice1_109_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_105 :
    Segment basis1 87360 entry1_105 91520 cut1_1430
      27636504580703016758844146777052470281616881136979413902838141121562681
      74243461576414340430444405245099254236297772328490245065539798911387320375353739989278799084237489421351215372072652480116834461682426901680219829824800279868849248187994379469750679559128088179773344147922
      57944213742321093015430893635011723039220512251803156368742514918254367386089709177289943607345315104610431671277021966302185999219157543059625621491645172786283352933769565730044210360346773585188633599240 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1365) (Segment.single tile1_1366)) (Segment.append (Segment.single tile1_1367) (Segment.single tile1_1368))) (Segment.append (Segment.append (Segment.single tile1_1369) (Segment.single tile1_1370)) (Segment.append (Segment.single tile1_1371) (Segment.single tile1_1372)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1373) (Segment.single tile1_1374)) (Segment.append (Segment.single tile1_1375) (Segment.single tile1_1376))) (Segment.append (Segment.append (Segment.single tile1_1377) (Segment.single tile1_1378)) (Segment.append (Segment.single tile1_1379) (Segment.single tile1_1380))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1381) (Segment.single tile1_1382)) (Segment.append (Segment.single tile1_1383) (Segment.single tile1_1384))) (Segment.append (Segment.append (Segment.single tile1_1385) (Segment.single tile1_1386)) (Segment.append (Segment.single tile1_1387) (Segment.single tile1_1388)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1389) (Segment.single tile1_1390)) (Segment.append (Segment.single tile1_1391) (Segment.single tile1_1392))) (Segment.append (Segment.append (Segment.single tile1_1393) (Segment.single tile1_1394)) (Segment.append (Segment.single tile1_1395) (Segment.single tile1_1396)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1397) (Segment.single tile1_1398)) (Segment.append (Segment.single tile1_1399) (Segment.single tile1_1400))) (Segment.append (Segment.append (Segment.single tile1_1401) (Segment.single tile1_1402)) (Segment.append (Segment.single tile1_1403) (Segment.single tile1_1404)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1405) (Segment.single tile1_1406)) (Segment.append (Segment.single tile1_1407) (Segment.single tile1_1408))) (Segment.append (Segment.append (Segment.single tile1_1409) (Segment.single tile1_1410)) (Segment.append (Segment.single tile1_1411) (Segment.single tile1_1412))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1413) (Segment.single tile1_1414)) (Segment.append (Segment.single tile1_1415) (Segment.single tile1_1416))) (Segment.append (Segment.append (Segment.single tile1_1417) (Segment.single tile1_1418)) (Segment.append (Segment.single tile1_1419) (Segment.single tile1_1420)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1421) (Segment.single tile1_1422)) (Segment.append (Segment.single tile1_1423) (Segment.single tile1_1424))) (Segment.append (Segment.append (Segment.single tile1_1425) (Segment.single tile1_1426)) (Segment.append (Segment.single tile1_1427) (Segment.append (Segment.single tile1_1428) (Segment.single tile1_1429))))))))

end Wits.Gaussian.Reference.Rule.Block

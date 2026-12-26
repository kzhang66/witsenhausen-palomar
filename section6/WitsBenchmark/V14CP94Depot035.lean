/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP94Depot014_T
public import WitsBenchmark.V14CP94Depot015_T
public import WitsBenchmark.V14CP94Depot013_T
public import WitsBenchmark.V14CP94Depot017_T
public import WitsBenchmark.V14CP94Depot034_T

@[expose] public section

/- V14NewAtlasTierLow -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_706_proofPlane0 : Clear 17825 18950 76 88 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane1 : Clear 18950 21700 76 88 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane2 : Clear 17825 18325 89 97 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane3 : Clear 18325 19700 89 97 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane4 : Clear 19700 21700 89 97 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane5 : Clear 17825 18325 98 101 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane6 : Clear 18325 19575 98 101 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane7 : Clear 19575 21700 98 101 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane8 : Clear 17825 18075 102 103 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane9 : Clear 18075 18700 102 103 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane10 : Clear 18700 20075 102 103 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane11 : Clear 20075 21700 102 103 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane12 : Clear 17825 17950 104 104 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane13 : Clear 17950 18200 104 104 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane14 : Clear 18200 18825 104 104 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane15 : Clear 18825 20075 104 104 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane16 : Clear 20075 21700 104 104 22 22 920 :=
  cover Risk27.mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPlane0 : Clear 17825 21700 76 104 22 22 920 :=
  (offset_split 88 (radius_split 18950 p94_706_proofPlane0 p94_706_proofPlane1) (offset_split 97 (radius_split 18325 p94_706_proofPlane2 (radius_split 19700 p94_706_proofPlane3 p94_706_proofPlane4)) (offset_split 101 (radius_split 18325 p94_706_proofPlane5 (radius_split 19575 p94_706_proofPlane6 p94_706_proofPlane7)) (offset_split 103 (radius_split 18075 p94_706_proofPlane8 (radius_split 18700 p94_706_proofPlane9 (radius_split 20075 p94_706_proofPlane10 p94_706_proofPlane11))) (radius_split 17950 p94_706_proofPlane12 (radius_split 18200 p94_706_proofPlane13 (radius_split 18825 p94_706_proofPlane14 (radius_split 20075 p94_706_proofPlane15 p94_706_proofPlane16))))))))

private theorem p94_706_proofPlane17 : Clear 18125 18750 105 108 22 22 920 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane18 : Clear 18750 20000 105 108 22 22 920 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane19 : Clear 20000 21700 105 108 22 22 920 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane20 : Clear 18125 19500 109 114 22 22 920 :=
  cover Risk27.mint4922_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane21 : Clear 19500 21700 109 114 22 22 920 :=
  cover Risk27.mint4922_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane22 : Clear 18125 19375 115 121 22 22 920 :=
  cover Risk27.mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane23 : Clear 19375 21700 115 121 22 22 920 :=
  cover Risk27.mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane24 : Clear 18125 21700 122 125 22 22 920 :=
  cover Risk27.mint5423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPlane1 : Clear 18125 21700 105 125 22 22 920 :=
  (offset_split 108 (radius_split 18750 p94_706_proofPlane17 (radius_split 20000 p94_706_proofPlane18 p94_706_proofPlane19)) (offset_split 114 (radius_split 19500 p94_706_proofPlane20 p94_706_proofPlane21) (offset_split 121 (radius_split 19375 p94_706_proofPlane22 p94_706_proofPlane23) p94_706_proofPlane24)))

private theorem p94_706_proofPlane25 : Clear 18650 21700 126 136 22 22 920 :=
  cover Risk27.mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane26 : Clear 18650 20400 137 151 22 22 920 :=
  cover Risk27.mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane27 : Clear 20400 21700 137 151 22 22 920 :=
  cover Risk27.mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPlane2 : Clear 18650 21700 126 151 22 22 920 :=
  (offset_split 136 p94_706_proofPlane25 (radius_split 20400 p94_706_proofPlane26 p94_706_proofPlane27))

private theorem p94_706_proofPlane28 : Clear 19300 21700 152 171 22 22 920 :=
  cover Risk27.mint6722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane29 : Clear 19300 20800 172 191 22 22 920 :=
  cover Risk27.mint7622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane30 : Clear 20800 21700 172 191 22 22 920 :=
  cover Risk27.mint7622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPlane3 : Clear 19300 21700 152 191 22 22 920 :=
  (offset_split 171 p94_706_proofPlane28 (radius_split 20800 p94_706_proofPlane29 p94_706_proofPlane30))

private theorem p94_706_proofPlane31 : Clear 20300 21425 192 208 22 22 920 :=
  cover Risk27.mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPlane32 : Clear 21425 21700 192 208 22 22 920 :=
  cover Risk27.mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPlane4 : Clear 20300 21700 192 208 22 22 920 :=
  (radius_split 21425 p94_706_proofPlane31 p94_706_proofPlane32)
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate

namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_706_proofRiver0 : Clear 16825 18075 76 89 22 22 940 :=
  cover Risk27.mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver1 : Clear 18075 21700 76 89 22 22 940 :=
  cover Risk27.mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver2 : Clear 16825 17450 90 98 22 22 940 :=
  cover Risk27.mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver3 : Clear 17450 18950 90 98 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver4 : Clear 18950 21700 90 98 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver5 : Clear 16825 17450 99 102 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver6 : Clear 17450 19075 99 102 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver7 : Clear 19075 21700 99 102 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver8 : Clear 16825 17450 103 104 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver9 : Clear 17450 18825 103 104 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver10 : Clear 18825 21700 103 104 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierRiver0 : Clear 16825 21700 76 104 22 22 940 :=
  (offset_split 89 (radius_split 18075 p94_706_proofRiver0 p94_706_proofRiver1) (offset_split 98 (radius_split 17450 p94_706_proofRiver2 (radius_split 18950 p94_706_proofRiver3 p94_706_proofRiver4)) (offset_split 102 (radius_split 17450 p94_706_proofRiver5 (radius_split 19075 p94_706_proofRiver6 p94_706_proofRiver7)) (radius_split 17450 p94_706_proofRiver8 (radius_split 18825 p94_706_proofRiver9 p94_706_proofRiver10)))))

private theorem p94_706_proofRiver11 : Clear 17125 17500 105 106 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver12 : Clear 17500 18250 105 106 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver13 : Clear 18250 20000 105 106 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver14 : Clear 20000 21700 105 106 22 22 940 :=
  cover Risk27.mint4722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver15 : Clear 17125 18500 107 108 22 22 940 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver16 : Clear 18500 21700 107 108 22 22 940 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver17 : Clear 17125 17750 109 113 22 22 940 :=
  cover Risk27.mint4922_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver18 : Clear 17750 19125 109 113 22 22 940 :=
  cover Risk27.mint4922_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver19 : Clear 19125 21700 109 113 22 22 940 :=
  cover Risk27.mint4922_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver20 : Clear 17125 18500 114 118 22 22 940 :=
  cover Risk27.mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver21 : Clear 18500 21700 114 118 22 22 940 :=
  cover Risk27.mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver22 : Clear 17125 18875 119 125 22 22 940 :=
  cover Risk27.mint5323_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver23 : Clear 18875 21700 119 125 22 22 940 :=
  cover Risk27.mint5323_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierRiver1 : Clear 17125 21700 105 125 22 22 940 :=
  (offset_split 106 (radius_split 17500 p94_706_proofRiver11 (radius_split 18250 p94_706_proofRiver12 (radius_split 20000 p94_706_proofRiver13 p94_706_proofRiver14))) (offset_split 108 (radius_split 18500 p94_706_proofRiver15 p94_706_proofRiver16) (offset_split 113 (radius_split 17750 p94_706_proofRiver17 (radius_split 19125 p94_706_proofRiver18 p94_706_proofRiver19)) (offset_split 118 (radius_split 18500 p94_706_proofRiver20 p94_706_proofRiver21) (radius_split 18875 p94_706_proofRiver22 p94_706_proofRiver23)))))

private theorem p94_706_proofRiver24 : Clear 17650 19025 126 137 22 22 940 :=
  cover Risk27.mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver25 : Clear 19025 21700 126 137 22 22 940 :=
  cover Risk27.mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver26 : Clear 17650 18150 138 151 22 22 940 :=
  cover Risk27.mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver27 : Clear 18150 19400 138 151 22 22 940 :=
  cover Risk27.mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver28 : Clear 19400 21700 138 151 22 22 940 :=
  cover Risk27.mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierRiver2 : Clear 17650 21700 126 151 22 22 940 :=
  (offset_split 137 (radius_split 19025 p94_706_proofRiver24 p94_706_proofRiver25) (radius_split 18150 p94_706_proofRiver26 (radius_split 19400 p94_706_proofRiver27 p94_706_proofRiver28)))

private theorem p94_706_proofRiver29 : Clear 18300 19925 152 171 22 22 940 :=
  cover Risk27.mint6722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver30 : Clear 19925 21700 152 171 22 22 940 :=
  cover Risk27.mint6722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver31 : Clear 18300 21700 172 185 22 22 940 :=
  cover Risk27.mint7622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver32 : Clear 18300 21700 186 191 22 22 940 :=
  cover Risk27.mint8322_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierRiver3 : Clear 18300 21700 152 191 22 22 940 :=
  (offset_split 171 (radius_split 19925 p94_706_proofRiver29 p94_706_proofRiver30) (offset_split 185 p94_706_proofRiver31 p94_706_proofRiver32))

private theorem p94_706_proofRiver33 : Clear 19300 21700 192 204 22 22 940 :=
  cover Risk27.mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofRiver34 : Clear 19300 21700 205 208 22 22 940 :=
  cover Risk27.mint9222_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierRiver4 : Clear 19300 21700 192 208 22 22 940 :=
  (offset_split 204 p94_706_proofRiver33 p94_706_proofRiver34)
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate

namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_706_proofPeak0 : Clear 15825 17200 76 88 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak1 : Clear 17200 21700 76 88 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak2 : Clear 15825 16700 89 97 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak3 : Clear 16700 19075 89 97 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak4 : Clear 19075 21700 89 97 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak5 : Clear 15825 16450 98 102 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak6 : Clear 16450 17950 98 102 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak7 : Clear 17950 21700 98 102 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak8 : Clear 15825 16575 103 104 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak9 : Clear 16575 18325 103 104 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak10 : Clear 18325 21700 103 104 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak11 : Clear 15825 16075 105 106 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak12 : Clear 16075 16575 105 106 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak13 : Clear 16575 17825 105 106 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak14 : Clear 17825 20700 105 106 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak15 : Clear 20700 21700 105 106 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak16 : Clear 15825 15950 107 107 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak17 : Clear 15950 16200 107 107 22 22 960 :=
  cover Risk27.mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak18 : Clear 16200 16825 107 107 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak19 : Clear 16825 18200 107 107 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak20 : Clear 18200 21575 107 107 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak21 : Clear 21575 21700 107 107 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPeak0 : Clear 15825 21700 76 107 22 22 960 :=
  (offset_split 88 (radius_split 17200 p94_706_proofPeak0 p94_706_proofPeak1) (offset_split 97 (radius_split 16700 p94_706_proofPeak2 (radius_split 19075 p94_706_proofPeak3 p94_706_proofPeak4)) (offset_split 102 (radius_split 16450 p94_706_proofPeak5 (radius_split 17950 p94_706_proofPeak6 p94_706_proofPeak7)) (offset_split 104 (radius_split 16575 p94_706_proofPeak8 (radius_split 18325 p94_706_proofPeak9 p94_706_proofPeak10)) (offset_split 106 (radius_split 16075 p94_706_proofPeak11 (radius_split 16575 p94_706_proofPeak12 (radius_split 17825 p94_706_proofPeak13 (radius_split 20700 p94_706_proofPeak14 p94_706_proofPeak15)))) (radius_split 15950 p94_706_proofPeak16 (radius_split 16200 p94_706_proofPeak17 (radius_split 16825 p94_706_proofPeak18 (radius_split 18200 p94_706_proofPeak19 (radius_split 21575 p94_706_proofPeak20 p94_706_proofPeak21))))))))))

private theorem p94_706_proofPeak22 : Clear 16200 16575 108 108 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak23 : Clear 16575 17450 108 108 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak24 : Clear 17450 19325 108 108 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak25 : Clear 19325 21700 108 108 22 22 960 :=
  cover Risk27.mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak26 : Clear 16200 16450 109 111 22 22 960 :=
  cover Risk27.mint4922_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak27 : Clear 16450 17075 109 111 22 22 960 :=
  cover Risk27.mint4922_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak28 : Clear 17075 18575 109 111 22 22 960 :=
  cover Risk27.mint4922_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak29 : Clear 18575 21700 109 111 22 22 960 :=
  cover Risk27.mint4922_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak30 : Clear 16200 17825 112 113 22 22 960 :=
  cover Risk27.mint5022_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak31 : Clear 17825 21700 112 113 22 22 960 :=
  cover Risk27.mint5022_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak32 : Clear 16200 16950 114 117 22 22 960 :=
  cover Risk27.mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak33 : Clear 16950 18700 114 117 22 22 960 :=
  cover Risk27.mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak34 : Clear 18700 21700 114 117 22 22 960 :=
  cover Risk27.mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak35 : Clear 16200 16700 118 125 22 22 960 :=
  cover Risk27.mint5323_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak36 : Clear 16700 17825 118 125 22 22 960 :=
  cover Risk27.mint5323_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak37 : Clear 17825 20200 118 125 22 22 960 :=
  cover Risk27.mint5323_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak38 : Clear 20200 21700 118 125 22 22 960 :=
  cover Risk27.mint5323_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPeak1 : Clear 16200 21700 108 125 22 22 960 :=
  (offset_split 108 (radius_split 16575 p94_706_proofPeak22 (radius_split 17450 p94_706_proofPeak23 (radius_split 19325 p94_706_proofPeak24 p94_706_proofPeak25))) (offset_split 111 (radius_split 16450 p94_706_proofPeak26 (radius_split 17075 p94_706_proofPeak27 (radius_split 18575 p94_706_proofPeak28 p94_706_proofPeak29))) (offset_split 113 (radius_split 17825 p94_706_proofPeak30 p94_706_proofPeak31) (offset_split 117 (radius_split 16950 p94_706_proofPeak32 (radius_split 18700 p94_706_proofPeak33 p94_706_proofPeak34)) (radius_split 16700 p94_706_proofPeak35 (radius_split 17825 p94_706_proofPeak36 (radius_split 20200 p94_706_proofPeak37 p94_706_proofPeak38)))))))

private theorem p94_706_proofPeak39 : Clear 16650 18400 126 134 22 22 960 :=
  cover Risk27.mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak40 : Clear 18400 21700 126 134 22 22 960 :=
  cover Risk27.mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak41 : Clear 16650 16900 135 148 22 22 960 :=
  cover Risk27.mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak42 : Clear 16900 17400 135 148 22 22 960 :=
  cover Risk27.mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak43 : Clear 17400 18650 135 148 22 22 960 :=
  cover Risk27.mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak44 : Clear 18650 21700 135 148 22 22 960 :=
  cover Risk27.mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak45 : Clear 16650 21700 149 151 22 22 960 :=
  cover Risk27.mint6722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPeak2 : Clear 16650 21700 126 151 22 22 960 :=
  (offset_split 134 (radius_split 18400 p94_706_proofPeak39 p94_706_proofPeak40) (offset_split 148 (radius_split 16900 p94_706_proofPeak41 (radius_split 17400 p94_706_proofPeak42 (radius_split 18650 p94_706_proofPeak43 p94_706_proofPeak44))) p94_706_proofPeak45))

private theorem p94_706_proofPeak46 : Clear 17300 18675 152 169 22 22 960 :=
  cover Risk27.mint6722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak47 : Clear 18675 21700 152 169 22 22 960 :=
  cover Risk27.mint6722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak48 : Clear 17300 18800 170 185 22 22 960 :=
  cover Risk27.mint7622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak49 : Clear 18800 21700 170 185 22 22 960 :=
  cover Risk27.mint7622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak50 : Clear 17300 21700 186 191 22 22 960 :=
  cover Risk27.mint8322_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPeak3 : Clear 17300 21700 152 191 22 22 960 :=
  (offset_split 169 (radius_split 18675 p94_706_proofPeak46 p94_706_proofPeak47) (offset_split 185 (radius_split 18800 p94_706_proofPeak48 p94_706_proofPeak49) p94_706_proofPeak50))

private theorem p94_706_proofPeak51 : Clear 18300 19800 192 203 22 22 960 :=
  cover Risk27.mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak52 : Clear 19800 21700 192 203 22 22 960 :=
  cover Risk27.mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_706_proofPeak53 : Clear 18300 21700 204 208 22 22 960 :=
  cover Risk27.mint9022_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPeak4 : Clear 18300 21700 192 208 22 22 960 :=
  (offset_split 203 (radius_split 19800 p94_706_proofPeak51 p94_706_proofPeak52) p94_706_proofPeak53)
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
end

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP94Depot014_T
public import WitsBenchmark.V14CP94Depot015_T
public import WitsBenchmark.V14CP94Depot013_T
public import WitsBenchmark.V14CP94Depot016_T
public import WitsBenchmark.V14CP94Depot036_T
public import WitsBenchmark.V14CP94Depot017_T
public import WitsBenchmark.V14CP94Depot034_T
public import WitsBenchmark.V14CP94Depot012_T

@[expose] public section

/- V14NewAtlasTierHigh -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_733_proofCove0 : Clear 15825 16450 76 91 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove1 : Clear 16450 18200 76 91 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove2 : Clear 18200 21700 76 91 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove3 : Clear 15825 16575 92 99 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove4 : Clear 16575 18325 92 99 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove5 : Clear 18325 21700 92 99 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove6 : Clear 15825 16200 100 103 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove7 : Clear 16200 17075 100 103 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove8 : Clear 17075 18700 100 103 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove9 : Clear 18700 21700 100 103 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove10 : Clear 15825 15950 104 105 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove11 : Clear 15950 16200 104 105 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove12 : Clear 16200 16825 104 105 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove13 : Clear 16825 17950 104 105 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove14 : Clear 17950 19825 104 105 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove15 : Clear 19825 21700 104 105 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCove0 : Clear 15825 21700 76 105 24 24 940 :=
  (offset_split 91 (radius_split 16450 p94_733_proofCove0 (radius_split 18200 p94_733_proofCove1 p94_733_proofCove2)) (offset_split 99 (radius_split 16575 p94_733_proofCove3 (radius_split 18325 p94_733_proofCove4 p94_733_proofCove5)) (offset_split 103 (radius_split 16200 p94_733_proofCove6 (radius_split 17075 p94_733_proofCove7 (radius_split 18700 p94_733_proofCove8 p94_733_proofCove9))) (radius_split 15950 p94_733_proofCove10 (radius_split 16200 p94_733_proofCove11 (radius_split 16825 p94_733_proofCove12 (radius_split 17950 p94_733_proofCove13 (radius_split 19825 p94_733_proofCove14 p94_733_proofCove15))))))))

private theorem p94_733_proofCove16 : Clear 16150 16525 106 106 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove17 : Clear 16525 17150 106 106 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove18 : Clear 17150 18275 106 106 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove19 : Clear 18275 20275 106 106 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove20 : Clear 20275 21700 106 106 24 24 940 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove21 : Clear 16150 16900 107 109 24 24 940 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove22 : Clear 16900 18275 107 109 24 24 940 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove23 : Clear 18275 20775 107 109 24 24 940 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove24 : Clear 20775 21700 107 109 24 24 940 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove25 : Clear 16150 16525 110 111 24 24 940 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove26 : Clear 16525 17150 110 111 24 24 940 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove27 : Clear 17150 18150 110 111 24 24 940 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove28 : Clear 18150 19775 110 111 24 24 940 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove29 : Clear 19775 21700 110 111 24 24 940 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove30 : Clear 16150 17025 112 117 24 24 940 :=
  cover mint5026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove31 : Clear 17025 18775 112 117 24 24 940 :=
  cover mint5026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove32 : Clear 18775 21700 112 117 24 24 940 :=
  cover mint5026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove33 : Clear 16150 18275 118 125 24 24 940 :=
  cover mint5326_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove34 : Clear 18275 21700 118 125 24 24 940 :=
  cover mint5326_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCove1 : Clear 16150 21700 106 125 24 24 940 :=
  (offset_split 106 (radius_split 16525 p94_733_proofCove16 (radius_split 17150 p94_733_proofCove17 (radius_split 18275 p94_733_proofCove18 (radius_split 20275 p94_733_proofCove19 p94_733_proofCove20)))) (offset_split 109 (radius_split 16900 p94_733_proofCove21 (radius_split 18275 p94_733_proofCove22 (radius_split 20775 p94_733_proofCove23 p94_733_proofCove24))) (offset_split 111 (radius_split 16525 p94_733_proofCove25 (radius_split 17150 p94_733_proofCove26 (radius_split 18150 p94_733_proofCove27 (radius_split 19775 p94_733_proofCove28 p94_733_proofCove29)))) (offset_split 117 (radius_split 17025 p94_733_proofCove30 (radius_split 18775 p94_733_proofCove31 p94_733_proofCove32)) (radius_split 18275 p94_733_proofCove33 p94_733_proofCove34)))))

private theorem p94_733_proofCove35 : Clear 16650 18650 126 137 24 24 940 :=
  cover mint5626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove36 : Clear 18650 21700 126 137 24 24 940 :=
  cover mint5626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove37 : Clear 16650 18275 138 151 24 24 940 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove38 : Clear 18275 21700 138 151 24 24 940 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCove2 : Clear 16650 21700 126 151 24 24 940 :=
  (offset_split 137 (radius_split 18650 p94_733_proofCove35 p94_733_proofCove36) (radius_split 18275 p94_733_proofCove37 p94_733_proofCove38))

private theorem p94_733_proofCove39 : Clear 17300 18675 152 156 24 24 940 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove40 : Clear 18675 21700 152 156 24 24 940 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove41 : Clear 17300 18675 157 177 24 24 940 :=
  cover mint6926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove42 : Clear 18675 21700 157 177 24 24 940 :=
  cover mint6926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove43 : Clear 17300 21700 178 191 24 24 940 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCove3 : Clear 17300 21700 152 191 24 24 940 :=
  (offset_split 156 (radius_split 18675 p94_733_proofCove39 p94_733_proofCove40) (offset_split 177 (radius_split 18675 p94_733_proofCove41 p94_733_proofCove42) p94_733_proofCove43))

private theorem p94_733_proofCove44 : Clear 18300 19800 192 199 24 24 940 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove45 : Clear 19800 21700 192 199 24 24 940 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCove4 : Clear 18300 21700 192 199 24 24 940 :=
  (radius_split 19800 p94_733_proofCove44 p94_733_proofCove45)

private theorem p94_733_proofCove46 : Clear 18500 19875 200 200 24 24 940 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove47 : Clear 19875 21700 200 200 24 24 940 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCove48 : Clear 18500 21700 201 208 24 24 940 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCove5 : Clear 18500 21700 200 208 24 24 940 :=
  (offset_split 200 (radius_split 19875 p94_733_proofCove46 p94_733_proofCove47) p94_733_proofCove48)
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27

namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_733_proofCoral0 : Clear 15825 16450 76 88 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral1 : Clear 16450 18450 76 88 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral2 : Clear 18450 21700 76 88 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral3 : Clear 15825 16075 89 97 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral4 : Clear 16075 16700 89 97 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral5 : Clear 16700 18450 89 97 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral6 : Clear 18450 21700 89 97 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral7 : Clear 15825 16200 98 101 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral8 : Clear 16200 17200 98 101 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral9 : Clear 17200 19575 98 101 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral10 : Clear 19575 21700 98 101 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral11 : Clear 15825 16075 102 103 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral12 : Clear 16075 16700 102 103 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral13 : Clear 16700 18200 102 103 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral14 : Clear 18200 21700 102 103 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral15 : Clear 15825 16075 104 104 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral16 : Clear 16075 16575 104 104 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral17 : Clear 16575 17700 104 104 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral18 : Clear 17700 20200 104 104 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral19 : Clear 20200 21700 104 104 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCoral0 : Clear 15825 21700 76 104 23 23 940 :=
  (offset_split 88 (radius_split 16450 p94_733_proofCoral0 (radius_split 18450 p94_733_proofCoral1 p94_733_proofCoral2)) (offset_split 97 (radius_split 16075 p94_733_proofCoral3 (radius_split 16700 p94_733_proofCoral4 (radius_split 18450 p94_733_proofCoral5 p94_733_proofCoral6))) (offset_split 101 (radius_split 16200 p94_733_proofCoral7 (radius_split 17200 p94_733_proofCoral8 (radius_split 19575 p94_733_proofCoral9 p94_733_proofCoral10))) (offset_split 103 (radius_split 16075 p94_733_proofCoral11 (radius_split 16700 p94_733_proofCoral12 (radius_split 18200 p94_733_proofCoral13 p94_733_proofCoral14))) (radius_split 16075 p94_733_proofCoral15 (radius_split 16575 p94_733_proofCoral16 (radius_split 17700 p94_733_proofCoral17 (radius_split 20200 p94_733_proofCoral18 p94_733_proofCoral19))))))))

private theorem p94_733_proofCoral20 : Clear 16125 16500 105 105 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral21 : Clear 16500 17250 105 105 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral22 : Clear 17250 18875 105 105 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral23 : Clear 18875 21700 105 105 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral24 : Clear 16125 16250 106 106 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral25 : Clear 16250 16500 106 106 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral26 : Clear 16500 17000 106 106 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral27 : Clear 17000 18000 106 106 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral28 : Clear 18000 20125 106 106 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral29 : Clear 20125 21700 106 106 23 23 940 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral30 : Clear 16125 17125 107 108 23 23 940 :=
  cover mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral31 : Clear 17125 19250 107 108 23 23 940 :=
  cover mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral32 : Clear 19250 21700 107 108 23 23 940 :=
  cover mint4823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral33 : Clear 16125 16875 109 111 23 23 940 :=
  cover mint4923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral34 : Clear 16875 18625 109 111 23 23 940 :=
  cover mint4923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral35 : Clear 18625 21700 109 111 23 23 940 :=
  cover mint4923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral36 : Clear 16125 16375 112 114 23 23 940 :=
  cover mint5023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral37 : Clear 16375 17000 112 114 23 23 940 :=
  cover mint5023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral38 : Clear 17000 18625 112 114 23 23 940 :=
  cover mint5023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral39 : Clear 18625 21700 112 114 23 23 940 :=
  cover mint5023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral40 : Clear 16125 17625 115 117 23 23 940 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral41 : Clear 17625 21700 115 117 23 23 940 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral42 : Clear 16125 17250 118 125 23 23 940 :=
  cover mint5323_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral43 : Clear 17250 20125 118 125 23 23 940 :=
  cover mint5323_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral44 : Clear 20125 21700 118 125 23 23 940 :=
  cover mint5323_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCoral1 : Clear 16125 21700 105 125 23 23 940 :=
  (offset_split 105 (radius_split 16500 p94_733_proofCoral20 (radius_split 17250 p94_733_proofCoral21 (radius_split 18875 p94_733_proofCoral22 p94_733_proofCoral23))) (offset_split 106 (radius_split 16250 p94_733_proofCoral24 (radius_split 16500 p94_733_proofCoral25 (radius_split 17000 p94_733_proofCoral26 (radius_split 18000 p94_733_proofCoral27 (radius_split 20125 p94_733_proofCoral28 p94_733_proofCoral29))))) (offset_split 108 (radius_split 17125 p94_733_proofCoral30 (radius_split 19250 p94_733_proofCoral31 p94_733_proofCoral32)) (offset_split 111 (radius_split 16875 p94_733_proofCoral33 (radius_split 18625 p94_733_proofCoral34 p94_733_proofCoral35)) (offset_split 114 (radius_split 16375 p94_733_proofCoral36 (radius_split 17000 p94_733_proofCoral37 (radius_split 18625 p94_733_proofCoral38 p94_733_proofCoral39))) (offset_split 117 (radius_split 17625 p94_733_proofCoral40 p94_733_proofCoral41) (radius_split 17250 p94_733_proofCoral42 (radius_split 20125 p94_733_proofCoral43 p94_733_proofCoral44))))))))

private theorem p94_733_proofCoral45 : Clear 16650 18400 126 136 23 23 940 :=
  cover mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral46 : Clear 18400 21700 126 136 23 23 940 :=
  cover mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral47 : Clear 16650 18150 137 147 23 23 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral48 : Clear 18150 21700 137 147 23 23 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral49 : Clear 16650 17150 148 152 23 23 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral50 : Clear 17150 18400 148 152 23 23 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral51 : Clear 18400 21700 148 152 23 23 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCoral2 : Clear 16650 21700 126 152 23 23 940 :=
  (offset_split 136 (radius_split 18400 p94_733_proofCoral45 p94_733_proofCoral46) (offset_split 147 (radius_split 18150 p94_733_proofCoral47 p94_733_proofCoral48) (radius_split 17150 p94_733_proofCoral49 (radius_split 18400 p94_733_proofCoral50 p94_733_proofCoral51))))

private theorem p94_733_proofCoral52 : Clear 17325 18825 153 153 23 23 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral53 : Clear 18825 21700 153 153 23 23 940 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral54 : Clear 17325 18825 154 173 23 23 940 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral55 : Clear 18825 21700 154 173 23 23 940 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral56 : Clear 17325 17825 174 191 23 23 940 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral57 : Clear 17825 18950 174 191 23 23 940 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral58 : Clear 18950 21700 174 191 23 23 940 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCoral3 : Clear 17325 21700 153 191 23 23 940 :=
  (offset_split 153 (radius_split 18825 p94_733_proofCoral52 p94_733_proofCoral53) (offset_split 173 (radius_split 18825 p94_733_proofCoral54 p94_733_proofCoral55) (radius_split 17825 p94_733_proofCoral56 (radius_split 18950 p94_733_proofCoral57 p94_733_proofCoral58))))

private theorem p94_733_proofCoral59 : Clear 18300 19300 192 204 23 23 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral60 : Clear 19300 21700 192 204 23 23 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral61 : Clear 18300 19300 205 207 23 23 940 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral62 : Clear 19300 21050 205 207 23 23 940 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral63 : Clear 21050 21700 205 207 23 23 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCoral4 : Clear 18300 21700 192 207 23 23 940 :=
  (offset_split 204 (radius_split 19300 p94_733_proofCoral59 p94_733_proofCoral60) (radius_split 19300 p94_733_proofCoral61 (radius_split 21050 p94_733_proofCoral62 p94_733_proofCoral63)))

private theorem p94_733_proofCoral64 : Clear 18700 19575 208 208 23 23 940 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral65 : Clear 19575 21075 208 208 23 23 940 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofCoral66 : Clear 21075 21700 208 208 23 23 940 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierCoral5 : Clear 18700 21700 208 208 23 23 940 :=
  (radius_split 19575 p94_733_proofCoral64 (radius_split 21075 p94_733_proofCoral65 p94_733_proofCoral66))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27

namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_733_proofPearl0 : Clear 15825 16700 76 91 25 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl1 : Clear 16700 19325 76 91 25 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl2 : Clear 19325 21700 76 91 25 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl3 : Clear 15825 16700 92 100 25 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl4 : Clear 16700 18950 92 100 25 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl5 : Clear 18950 21700 92 100 25 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl6 : Clear 15825 16700 101 104 25 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl7 : Clear 16700 18700 101 104 25 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl8 : Clear 18700 21700 101 104 25 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPearl0 : Clear 15825 21700 76 104 25 26 920 :=
  (offset_split 91 (radius_split 16700 p94_733_proofPearl0 (radius_split 19325 p94_733_proofPearl1 p94_733_proofPearl2)) (offset_split 100 (radius_split 16700 p94_733_proofPearl3 (radius_split 18950 p94_733_proofPearl4 p94_733_proofPearl5)) (radius_split 16700 p94_733_proofPearl6 (radius_split 18700 p94_733_proofPearl7 p94_733_proofPearl8))))

private theorem p94_733_proofPearl9 : Clear 16125 16625 105 111 25 26 920 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl10 : Clear 16625 17625 105 111 25 26 920 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl11 : Clear 17625 19375 105 111 25 26 920 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl12 : Clear 19375 21700 105 111 25 26 920 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl13 : Clear 16125 18000 112 121 25 26 920 :=
  cover mint5026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl14 : Clear 18000 21700 112 121 25 26 920 :=
  cover mint5026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl15 : Clear 16125 21700 122 125 25 26 920 :=
  cover mint5326_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPearl1 : Clear 16125 21700 105 125 25 26 920 :=
  (offset_split 111 (radius_split 16625 p94_733_proofPearl9 (radius_split 17625 p94_733_proofPearl10 (radius_split 19375 p94_733_proofPearl11 p94_733_proofPearl12))) (offset_split 121 (radius_split 18000 p94_733_proofPearl13 p94_733_proofPearl14) p94_733_proofPearl15))

private theorem p94_733_proofPearl16 : Clear 16650 21700 126 138 25 26 920 :=
  cover mint5626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl17 : Clear 16650 21700 139 151 25 26 920 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPearl2 : Clear 16650 21700 126 151 25 26 920 :=
  (offset_split 138 p94_733_proofPearl16 p94_733_proofPearl17)

private theorem p94_733_proofPearl18 : Clear 17300 21700 152 158 25 26 920 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl19 : Clear 17300 21700 159 180 25 26 920 :=
  cover mint6926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl20 : Clear 17300 21700 181 191 25 26 920 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPearl3 : Clear 17300 21700 152 191 25 26 920 :=
  (offset_split 158 p94_733_proofPearl18 (offset_split 180 p94_733_proofPearl19 p94_733_proofPearl20))

private theorem p94_733_proofPearl21 : Clear 18300 19800 192 208 25 26 920 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofPearl22 : Clear 19800 21700 192 208 25 26 920 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierPearl4 : Clear 18300 21700 192 208 25 26 920 :=
  (radius_split 19800 p94_733_proofPearl21 p94_733_proofPearl22)
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27

namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_733_proofHilltop0 : Clear 17825 18825 76 88 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop1 : Clear 18825 21700 76 88 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop2 : Clear 17825 19075 89 95 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop3 : Clear 19075 21700 89 95 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop4 : Clear 17825 19200 96 98 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop5 : Clear 19200 21700 96 98 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop6 : Clear 17825 18325 99 101 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop7 : Clear 18325 19575 99 101 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop8 : Clear 19575 21700 99 101 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop9 : Clear 17825 17950 102 103 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop10 : Clear 17950 18200 102 103 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop11 : Clear 18200 18825 102 103 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop12 : Clear 18825 20200 102 103 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop13 : Clear 20200 21700 102 103 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierHilltop0 : Clear 17825 21700 76 103 23 23 920 :=
  (offset_split 88 (radius_split 18825 p94_733_proofHilltop0 p94_733_proofHilltop1) (offset_split 95 (radius_split 19075 p94_733_proofHilltop2 p94_733_proofHilltop3) (offset_split 98 (radius_split 19200 p94_733_proofHilltop4 p94_733_proofHilltop5) (offset_split 101 (radius_split 18325 p94_733_proofHilltop6 (radius_split 19575 p94_733_proofHilltop7 p94_733_proofHilltop8)) (radius_split 17950 p94_733_proofHilltop9 (radius_split 18200 p94_733_proofHilltop10 (radius_split 18825 p94_733_proofHilltop11 (radius_split 20200 p94_733_proofHilltop12 p94_733_proofHilltop13))))))))

private theorem p94_733_proofHilltop14 : Clear 18100 18475 104 104 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop15 : Clear 18475 19350 104 104 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop16 : Clear 19350 21225 104 104 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop17 : Clear 21225 21700 104 104 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop18 : Clear 18100 19100 105 108 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop19 : Clear 19100 20975 105 108 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop20 : Clear 20975 21700 105 108 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop21 : Clear 18100 19350 109 115 23 23 920 :=
  cover mint4923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop22 : Clear 19350 21700 109 115 23 23 920 :=
  cover mint4923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop23 : Clear 18100 21700 116 119 23 23 920 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop24 : Clear 18100 21700 120 125 23 23 920 :=
  cover mint5323_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierHilltop1 : Clear 18100 21700 104 125 23 23 920 :=
  (offset_split 104 (radius_split 18475 p94_733_proofHilltop14 (radius_split 19350 p94_733_proofHilltop15 (radius_split 21225 p94_733_proofHilltop16 p94_733_proofHilltop17))) (offset_split 108 (radius_split 19100 p94_733_proofHilltop18 (radius_split 20975 p94_733_proofHilltop19 p94_733_proofHilltop20)) (offset_split 115 (radius_split 19350 p94_733_proofHilltop21 p94_733_proofHilltop22) (offset_split 119 p94_733_proofHilltop23 p94_733_proofHilltop24))))

private theorem p94_733_proofHilltop25 : Clear 18650 21700 126 139 23 23 920 :=
  cover mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop26 : Clear 18650 21700 140 151 23 23 920 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierHilltop2 : Clear 18650 21700 126 151 23 23 920 :=
  (offset_split 139 p94_733_proofHilltop25 p94_733_proofHilltop26)

private theorem p94_733_proofHilltop27 : Clear 19300 21700 152 156 23 23 920 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop28 : Clear 19300 21700 157 176 23 23 920 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofHilltop29 : Clear 19300 21700 177 191 23 23 920 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierHilltop3 : Clear 19300 21700 152 191 23 23 920 :=
  (offset_split 156 p94_733_proofHilltop27 (offset_split 176 p94_733_proofHilltop28 p94_733_proofHilltop29))

private theorem p94_733_proofHilltop30 : Clear 20300 21700 192 208 23 23 920 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierHilltop4 : Clear 20300 21700 192 208 23 23 920 :=
  p94_733_proofHilltop30
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27

namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_733_proofOcean0 : Clear 17825 21700 76 87 24 24 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean1 : Clear 17825 19200 88 97 24 24 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean2 : Clear 19200 21700 88 97 24 24 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean3 : Clear 17825 19075 98 101 24 24 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean4 : Clear 19075 21700 98 101 24 24 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean5 : Clear 17825 18200 102 104 24 24 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean6 : Clear 18200 18950 102 104 24 24 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean7 : Clear 18950 20200 102 104 24 24 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean8 : Clear 20200 21700 102 104 24 24 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierOcean0 : Clear 17825 21700 76 104 24 24 920 :=
  (offset_split 87 p94_733_proofOcean0 (offset_split 97 (radius_split 19200 p94_733_proofOcean1 p94_733_proofOcean2) (offset_split 101 (radius_split 19075 p94_733_proofOcean3 p94_733_proofOcean4) (radius_split 18200 p94_733_proofOcean5 (radius_split 18950 p94_733_proofOcean6 (radius_split 20200 p94_733_proofOcean7 p94_733_proofOcean8))))))

private theorem p94_733_proofOcean9 : Clear 18125 19375 105 107 24 24 920 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean10 : Clear 19375 21250 105 107 24 24 920 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean11 : Clear 21250 21700 105 107 24 24 920 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean12 : Clear 18125 19500 108 111 24 24 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean13 : Clear 19500 21700 108 111 24 24 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean14 : Clear 18125 20000 112 119 24 24 920 :=
  cover mint5026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean15 : Clear 20000 21700 112 119 24 24 920 :=
  cover mint5026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean16 : Clear 18125 21700 120 125 24 24 920 :=
  cover mint5326_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierOcean1 : Clear 18125 21700 105 125 24 24 920 :=
  (offset_split 107 (radius_split 19375 p94_733_proofOcean9 (radius_split 21250 p94_733_proofOcean10 p94_733_proofOcean11)) (offset_split 111 (radius_split 19500 p94_733_proofOcean12 p94_733_proofOcean13) (offset_split 119 (radius_split 20000 p94_733_proofOcean14 p94_733_proofOcean15) p94_733_proofOcean16)))

private theorem p94_733_proofOcean17 : Clear 18650 21700 126 139 24 24 920 :=
  cover mint5626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean18 : Clear 18650 21700 140 151 24 24 920 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierOcean2 : Clear 18650 21700 126 151 24 24 920 :=
  (offset_split 139 p94_733_proofOcean17 p94_733_proofOcean18)

private theorem p94_733_proofOcean19 : Clear 19300 21700 152 157 24 24 920 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean20 : Clear 19300 21700 158 179 24 24 920 :=
  cover mint6926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean21 : Clear 19300 21700 180 191 24 24 920 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierOcean3 : Clear 19300 21700 152 191 24 24 920 :=
  (offset_split 157 p94_733_proofOcean19 (offset_split 179 p94_733_proofOcean20 p94_733_proofOcean21))

private theorem p94_733_proofOcean22 : Clear 20300 21700 192 201 24 24 920 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofOcean23 : Clear 20300 21700 202 208 24 24 920 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierOcean4 : Clear 20300 21700 192 208 24 24 920 :=
  (offset_split 201 p94_733_proofOcean22 p94_733_proofOcean23)
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27

namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_733_proofMesa0 : Clear 17825 21700 76 90 25 26 900 :=
  cover mint4526_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofMesa1 : Clear 17825 21700 91 96 25 26 900 :=
  cover mint4526_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofMesa2 : Clear 17825 18450 97 104 25 26 900 :=
  cover mint4526_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofMesa3 : Clear 18450 19700 97 104 25 26 900 :=
  cover mint4526_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofMesa4 : Clear 19700 21700 97 104 25 26 900 :=
  cover mint4526_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierMesa0 : Clear 17825 21700 76 104 25 26 900 :=
  (offset_split 90 p94_733_proofMesa0 (offset_split 96 p94_733_proofMesa1 (radius_split 18450 p94_733_proofMesa2 (radius_split 19700 p94_733_proofMesa3 p94_733_proofMesa4))))

private theorem p94_733_proofMesa5 : Clear 18125 21700 105 108 25 26 900 :=
  cover mint4726_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofMesa6 : Clear 18125 21700 109 113 25 26 900 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofMesa7 : Clear 18125 21700 114 125 25 26 900 :=
  cover mint5126_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierMesa1 : Clear 18125 21700 105 125 25 26 900 :=
  (offset_split 108 p94_733_proofMesa5 (offset_split 113 p94_733_proofMesa6 p94_733_proofMesa7))

private theorem p94_733_proofMesa8 : Clear 18650 21700 126 146 25 26 900 :=
  cover mint5626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofMesa9 : Clear 18650 21700 147 151 25 26 900 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierMesa2 : Clear 18650 21700 126 151 25 26 900 :=
  (offset_split 146 p94_733_proofMesa8 p94_733_proofMesa9)

private theorem p94_733_proofMesa10 : Clear 19300 21700 152 165 25 26 900 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofMesa11 : Clear 19300 21700 166 188 25 26 900 :=
  cover mint6926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_733_proofMesa12 : Clear 19300 21700 189 191 25 26 900 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierMesa3 : Clear 19300 21700 152 191 25 26 900 :=
  (offset_split 165 p94_733_proofMesa10 (offset_split 188 p94_733_proofMesa11 p94_733_proofMesa12))

private theorem p94_733_proofMesa13 : Clear 20300 21700 192 208 25 26 900 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tierMesa4 : Clear 20300 21700 192 208 25 26 900 :=
  p94_733_proofMesa13
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

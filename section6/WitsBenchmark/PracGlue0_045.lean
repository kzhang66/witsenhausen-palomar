/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice0_045_F
public import WitsBenchmark.PracSlice0_046_F
public import WitsBenchmark.PracSlice0_047_F
public import WitsBenchmark.PracSlice0_048_F
public import WitsBenchmark.PracSlice0_049_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series0_045 :
    Segment basis0 37440 entry0_045 41600 cut0_0650
      27700915428601755888554834342914870878330381101052897293
      641051584323307769367043466501948992906441990674646404053320706768218500910739806039251467289287243572484939423254460737131855074866260174472012942938234472743031249861031157049494411936141378567
      641051490371306026125511538027789550428412658703511855701738451500378853049144828093480172962598691652033086624633526612360415407187048172059181878716285476946694584934878605249364048715737661617 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0585) (Segment.single tile0_0586)) (Segment.append (Segment.single tile0_0587) (Segment.single tile0_0588))) (Segment.append (Segment.append (Segment.single tile0_0589) (Segment.single tile0_0590)) (Segment.append (Segment.single tile0_0591) (Segment.single tile0_0592)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0593) (Segment.single tile0_0594)) (Segment.append (Segment.single tile0_0595) (Segment.single tile0_0596))) (Segment.append (Segment.append (Segment.single tile0_0597) (Segment.single tile0_0598)) (Segment.append (Segment.single tile0_0599) (Segment.single tile0_0600))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0601) (Segment.single tile0_0602)) (Segment.append (Segment.single tile0_0603) (Segment.single tile0_0604))) (Segment.append (Segment.append (Segment.single tile0_0605) (Segment.single tile0_0606)) (Segment.append (Segment.single tile0_0607) (Segment.single tile0_0608)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0609) (Segment.single tile0_0610)) (Segment.append (Segment.single tile0_0611) (Segment.single tile0_0612))) (Segment.append (Segment.append (Segment.single tile0_0613) (Segment.single tile0_0614)) (Segment.append (Segment.single tile0_0615) (Segment.single tile0_0616)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0617) (Segment.single tile0_0618)) (Segment.append (Segment.single tile0_0619) (Segment.single tile0_0620))) (Segment.append (Segment.append (Segment.single tile0_0621) (Segment.single tile0_0622)) (Segment.append (Segment.single tile0_0623) (Segment.single tile0_0624)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0625) (Segment.single tile0_0626)) (Segment.append (Segment.single tile0_0627) (Segment.single tile0_0628))) (Segment.append (Segment.append (Segment.single tile0_0629) (Segment.single tile0_0630)) (Segment.append (Segment.single tile0_0631) (Segment.single tile0_0632))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0633) (Segment.single tile0_0634)) (Segment.append (Segment.single tile0_0635) (Segment.single tile0_0636))) (Segment.append (Segment.append (Segment.single tile0_0637) (Segment.single tile0_0638)) (Segment.append (Segment.single tile0_0639) (Segment.single tile0_0640)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0641) (Segment.single tile0_0642)) (Segment.append (Segment.single tile0_0643) (Segment.single tile0_0644))) (Segment.append (Segment.append (Segment.single tile0_0645) (Segment.single tile0_0646)) (Segment.append (Segment.single tile0_0647) (Segment.append (Segment.single tile0_0648) (Segment.single tile0_0649))))))))

end Wits.Gaussian.Reference.Rule.Block

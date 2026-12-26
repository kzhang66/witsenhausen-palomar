/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice0_018_F_M
public import WitsBenchmark.PracSlice0_021_F_M
public import WitsBenchmark.PracSlice0_023_F_M

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series0_020 :
    Segment basis0 16640 entry0_020 20800 cut0_0325
      709089491316246655695019910141042186767
      33986437486483890463356408419015202545646340256670228947213663156164098556401528580504916030021108446187899454936742298948979676357622371887130976957150415448176768628113303491635
      33986436493535591518979580341139134597927609470702536555470422695753376276087899382511178164116800829073635019139539202675646510967059845969977529214886770050119586186639501185714 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0260) (Segment.single tile0_0261)) (Segment.append (Segment.single tile0_0262) (Segment.single tile0_0263))) (Segment.append (Segment.append (Segment.single tile0_0264) (Segment.single tile0_0265)) (Segment.append (Segment.single tile0_0266) (Segment.single tile0_0267)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0268) (Segment.single tile0_0269)) (Segment.append (Segment.single tile0_0270) (Segment.single tile0_0271))) (Segment.append (Segment.append (Segment.single tile0_0272) (Segment.single tile0_0273)) (Segment.append (Segment.single tile0_0274) (Segment.single tile0_0275))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0276) (Segment.single tile0_0277)) (Segment.append (Segment.single tile0_0278) (Segment.single tile0_0279))) (Segment.append (Segment.append (Segment.single tile0_0280) (Segment.single tile0_0281)) (Segment.append (Segment.single tile0_0282) (Segment.single tile0_0283)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0284) (Segment.single tile0_0285)) (Segment.append (Segment.single tile0_0286) (Segment.single tile0_0287))) (Segment.append (Segment.append (Segment.single tile0_0288) (Segment.single tile0_0289)) (Segment.append (Segment.single tile0_0290) (Segment.single tile0_0291)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0292) (Segment.single tile0_0293)) (Segment.append (Segment.single tile0_0294) (Segment.single tile0_0295))) (Segment.append (Segment.append (Segment.single tile0_0296) (Segment.single tile0_0297)) (Segment.append (Segment.single tile0_0298) (Segment.single tile0_0299)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0300) (Segment.single tile0_0301)) (Segment.append (Segment.single tile0_0302) (Segment.single tile0_0303))) (Segment.append (Segment.append (Segment.single tile0_0304) (Segment.single tile0_0305)) (Segment.append (Segment.single tile0_0306) (Segment.single tile0_0307))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0308) (Segment.single tile0_0309)) (Segment.append (Segment.single tile0_0310) (Segment.single tile0_0311))) (Segment.append (Segment.append (Segment.single tile0_0312) (Segment.single tile0_0313)) (Segment.append (Segment.single tile0_0314) (Segment.single tile0_0315)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0316) (Segment.single tile0_0317)) (Segment.append (Segment.single tile0_0318) (Segment.single tile0_0319))) (Segment.append (Segment.append (Segment.single tile0_0320) (Segment.single tile0_0321)) (Segment.append (Segment.single tile0_0322) (Segment.append (Segment.single tile0_0323) (Segment.single tile0_0324))))))))

end Wits.Gaussian.Reference.Rule.Block

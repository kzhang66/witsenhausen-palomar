/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice0_075_F
public import WitsBenchmark.PracSlice0_076_F
public import WitsBenchmark.PracSlice0_077_F
public import WitsBenchmark.PracSlice0_078_F
public import WitsBenchmark.PracSlice0_079_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series0_075 :
    Segment basis0 62400 entry0_075 66560 cut0_1040
      25715406360816680147421509852024345793016565319321605067305549084354
      123365031815674191162106327186425192676634827971017364251679990018835096722182876166660390569671853146299397901332675319309872308973832723374594646493275625369764841424613520891293949018478982905387943262934
      123364568505286278065569393856502412798075930972788407736891384141735438549296159882141115165943635366364442348643589819928984356743697917167493217727198173380529983094290501884528881497692093433015639739041 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0975) (Segment.single tile0_0976)) (Segment.append (Segment.single tile0_0977) (Segment.single tile0_0978))) (Segment.append (Segment.append (Segment.single tile0_0979) (Segment.single tile0_0980)) (Segment.append (Segment.single tile0_0981) (Segment.single tile0_0982)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0983) (Segment.single tile0_0984)) (Segment.append (Segment.single tile0_0985) (Segment.single tile0_0986))) (Segment.append (Segment.append (Segment.single tile0_0987) (Segment.single tile0_0988)) (Segment.append (Segment.single tile0_0989) (Segment.single tile0_0990))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0991) (Segment.single tile0_0992)) (Segment.append (Segment.single tile0_0993) (Segment.single tile0_0994))) (Segment.append (Segment.append (Segment.single tile0_0995) (Segment.single tile0_0996)) (Segment.append (Segment.single tile0_0997) (Segment.single tile0_0998)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0999) (Segment.single tile0_1000)) (Segment.append (Segment.single tile0_1001) (Segment.single tile0_1002))) (Segment.append (Segment.append (Segment.single tile0_1003) (Segment.single tile0_1004)) (Segment.append (Segment.single tile0_1005) (Segment.single tile0_1006)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_1007) (Segment.single tile0_1008)) (Segment.append (Segment.single tile0_1009) (Segment.single tile0_1010))) (Segment.append (Segment.append (Segment.single tile0_1011) (Segment.single tile0_1012)) (Segment.append (Segment.single tile0_1013) (Segment.single tile0_1014)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_1015) (Segment.single tile0_1016)) (Segment.append (Segment.single tile0_1017) (Segment.single tile0_1018))) (Segment.append (Segment.append (Segment.single tile0_1019) (Segment.single tile0_1020)) (Segment.append (Segment.single tile0_1021) (Segment.single tile0_1022))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_1023) (Segment.single tile0_1024)) (Segment.append (Segment.single tile0_1025) (Segment.single tile0_1026))) (Segment.append (Segment.append (Segment.single tile0_1027) (Segment.single tile0_1028)) (Segment.append (Segment.single tile0_1029) (Segment.single tile0_1030)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_1031) (Segment.single tile0_1032)) (Segment.append (Segment.single tile0_1033) (Segment.single tile0_1034))) (Segment.append (Segment.append (Segment.single tile0_1035) (Segment.single tile0_1036)) (Segment.append (Segment.single tile0_1037) (Segment.append (Segment.single tile0_1038) (Segment.single tile0_1039))))))))

end Wits.Gaussian.Reference.Rule.Block

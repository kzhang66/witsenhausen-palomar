/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_075_F
public import WitsBenchmark.PracSlice1_076_F
public import WitsBenchmark.PracSlice1_077_F
public import WitsBenchmark.PracSlice1_078_F
public import WitsBenchmark.PracSlice1_079_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_075 :
    Segment basis1 62400 entry1_075 66560 cut1_1040
      25715406360816687411981626343959042606113215838175084202877973918526
      123365031815673082304995024321990368412660332512121651188748991595483770081738760387644989814662663686374754623110596905509726057510454484910304863255285634647486083724102981795932969725616145773837739086390
      123364568505285169179132290824331362661416259112048495666868946389289576438356657429404117926944673308935384678890593020560190040982985826131250158589401930418442013883045671016221285169480746328698102437011 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0975) (Segment.single tile1_0976)) (Segment.append (Segment.single tile1_0977) (Segment.single tile1_0978))) (Segment.append (Segment.append (Segment.single tile1_0979) (Segment.single tile1_0980)) (Segment.append (Segment.single tile1_0981) (Segment.single tile1_0982)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0983) (Segment.single tile1_0984)) (Segment.append (Segment.single tile1_0985) (Segment.single tile1_0986))) (Segment.append (Segment.append (Segment.single tile1_0987) (Segment.single tile1_0988)) (Segment.append (Segment.single tile1_0989) (Segment.single tile1_0990))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0991) (Segment.single tile1_0992)) (Segment.append (Segment.single tile1_0993) (Segment.single tile1_0994))) (Segment.append (Segment.append (Segment.single tile1_0995) (Segment.single tile1_0996)) (Segment.append (Segment.single tile1_0997) (Segment.single tile1_0998)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0999) (Segment.single tile1_1000)) (Segment.append (Segment.single tile1_1001) (Segment.single tile1_1002))) (Segment.append (Segment.append (Segment.single tile1_1003) (Segment.single tile1_1004)) (Segment.append (Segment.single tile1_1005) (Segment.single tile1_1006)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1007) (Segment.single tile1_1008)) (Segment.append (Segment.single tile1_1009) (Segment.single tile1_1010))) (Segment.append (Segment.append (Segment.single tile1_1011) (Segment.single tile1_1012)) (Segment.append (Segment.single tile1_1013) (Segment.single tile1_1014)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1015) (Segment.single tile1_1016)) (Segment.append (Segment.single tile1_1017) (Segment.single tile1_1018))) (Segment.append (Segment.append (Segment.single tile1_1019) (Segment.single tile1_1020)) (Segment.append (Segment.single tile1_1021) (Segment.single tile1_1022))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1023) (Segment.single tile1_1024)) (Segment.append (Segment.single tile1_1025) (Segment.single tile1_1026))) (Segment.append (Segment.append (Segment.single tile1_1027) (Segment.single tile1_1028)) (Segment.append (Segment.single tile1_1029) (Segment.single tile1_1030)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1031) (Segment.single tile1_1032)) (Segment.append (Segment.single tile1_1033) (Segment.single tile1_1034))) (Segment.append (Segment.append (Segment.single tile1_1035) (Segment.single tile1_1036)) (Segment.append (Segment.single tile1_1037) (Segment.append (Segment.single tile1_1038) (Segment.single tile1_1039))))))))

end Wits.Gaussian.Reference.Rule.Block

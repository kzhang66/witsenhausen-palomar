/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14NewRapidRowsLowerGrid
public import WitsBenchmark.V14NewRapidRows34Bid4_T
public import WitsBenchmark.V14NewRapidRows34Bid3_T
public import WitsBenchmark.BP_V14NewRapidRows60Pack5_M

@[expose] public section

/- Bands -/
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial45_27_27
private theorem trial0 : blockTotal (blockTerm 45 103283393593330679808 635) 127 = 2430226031709144536207615439497 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 45 103283393593330679808 635) (127+x)) 127 = 35826339565329898942741840915051 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 45 103283393593330679808 635) (254+x)) 127 = 353565677816406705112924678979929 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 45 103283393593330679808 635) (381+x)) 127 = 2085957487352822274423264915542633 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 45 103283393593330679808 635) (508+x)) 127 = 3165832862553276572405782936703727 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 45 1429622665712490752 27 680 (fun _ => (635,103283393593330679808))) (0+x)) 100 = 111291073702428991397551293876984699329687316552881784211861 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 45 1429622665712490752 27 680 (fun _ => (635,103283393593330679808))) (0+x)) (100+x)) 100 = 1482030179422693349366587310884218034286641658020090198026925 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 45 1429622665712490752 27 680 (fun _ => (635,103283393593330679808))) (0+x)) (200+x)) 100 = 15819146672640474378795764633332850014543367261827678438262597 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 45 1429622665712490752 27 680 (fun _ => (635,103283393593330679808))) (0+x)) (300+x)) 100 = 137546435126286578791311539381359707894423891921137231484771422 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 45 1429622665712490752 27 680 (fun _ => (635,103283393593330679808))) (0+x)) (400+x)) 100 = 1006934252204689754465641840257859004417180751742723108678308061 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 45 1429622665712490752 27 680 (fun _ => (635,103283393593330679808))) (500+x)) 100 = 6772023830164349431047349894449651557542098788078888284794178535 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 45 1429622665712490752 27 680 (fun _ => (635,103283393593330679808))) (500+x)) (100+x)) 100 = 51260745749014177479337843460915218435028489023507572778248470597 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 45 1429622665712490752 27 680 (fun _ => (635,103283393593330679808))) (500+x)) (200+x)) 100 = 35541994605761896969112433267697778556595670931256129476317109205 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 45 1429622665712490752 27 680 (fun _ => (635,103283393593330679808))) (500+x)) (300+x)) 100 = 6385048799293530375319502803818814876276270555066130818358346924 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 45 1429622665712490752 27 680 (fun _ => (635,103283393593330679808))) (500+x)) (400+x)) 100 = 887644292427074662445867992195073203648012671537876360723518752 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 45 1429622665712490752 27 680 (fun _ => (635,103283393593330679808))) (1000+x)) 100 = 97423521925994627290265421385008946401607588366742979919858078 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 45 1429622665712490752 27 680 (fun _ => (635,103283393593330679808))) (1000+x)) (100+x)) 100 = 8389770445250605809963371781682320021349101770169197110560020 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 45 1429622665712490752 27 680 (fun _ => (635,103283393593330679808))) (1000+x)) (200+x)) 100 = 564967686765049378434507084211679790645885070064127721001196 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 45 1429622665712490752 27 680 (fun _ => (635,103283393593330679808))) (1000+x)) (300+x)) 100 = 29737020269585127472434186089411162545564774808481725374302 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 45 1429622665712490752 27 680 (fun _ => (635,103283393593330679808))) (1000+x)) (400+x)) 100 = 1223125726280898253771684991943492926013689255675454933269 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 45 1429622665712490752 27 680 (fun _ => (635,103283393593330679808))) (1500+x)) 100 = 39305813411384675233559526437429023335045747095546297177 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 45 1429622665712490752 27 680 (fun _ => (635,103283393593330679808))) (1500+x)) (100+x)) 100 = 986666633018425600027044188683026333671283268929536031 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 45 1429622665712490752 27 680 (fun _ => (635,103283393593330679808))) (1500+x)) (200+x)) 100 = 19343326246138652143280405598494679055533813717973556 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 45 1429622665712490752 27 680 (fun _ => (635,103283393593330679808))) (1500+x)) (300+x)) 100 = 296115774967479461777420079311773642812610136277181 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 45 1429622665712490752 27 680 (fun _ => (635,103283393593330679808))) (1500+x)) (400+x)) 100 = 3539061026123633571007964794483788859239812012641 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial45_27_27
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial45_28_29
private theorem trial0 : blockTotal (blockTerm 45 84561290617129172992 645) 129 = 2549282312098153254474817343694 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 45 84561290617129172992 645) (129+x)) 129 = 38869956998349541047704605936264 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 45 84561290617129172992 645) (258+x)) 129 = 391571658382364570891902150942822 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 45 84561290617129172992 645) (387+x)) 129 = 2287759240559725264730272957975593 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 45 84561290617129172992 645) (516+x)) 129 = 3081512627980119379793903464584570 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 45 1337388945343942912 29 690 (fun _ => (645,84561290617129172992))) (0+x)) 100 = 96077868477944198378921498143825002851632005896775492575121 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 45 1337388945343942912 29 690 (fun _ => (645,84561290617129172992))) (0+x)) (100+x)) 100 = 1302536265505104047384233760304356449720609233133470288209704 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 45 1337388945343942912 29 690 (fun _ => (645,84561290617129172992))) (0+x)) (200+x)) 100 = 14123458342013038292392175954668684597161154046885430887264288 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 45 1337388945343942912 29 690 (fun _ => (645,84561290617129172992))) (0+x)) (300+x)) 100 = 124332377033425204085649323585715281596364671624183222190913255 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 45 1337388945343942912 29 690 (fun _ => (645,84561290617129172992))) (0+x)) (400+x)) 100 = 915897509077416498973630896041640223917198379878943488555100034 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 45 1337388945343942912 29 690 (fun _ => (645,84561290617129172992))) (500+x)) 100 = 6098265810768462355203720312577039028781245508979961435382171088 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 45 1337388945343942912 29 690 (fun _ => (645,84561290617129172992))) (500+x)) (100+x)) 100 = 47484923061484987512011120482993563106789338345911934856701005514 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 45 1337388945343942912 29 690 (fun _ => (645,84561290617129172992))) (500+x)) (200+x)) 100 = 39171980612275907897021051024814071340870056671483573992976021817 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 45 1337388945343942912 29 690 (fun _ => (645,84561290617129172992))) (500+x)) (300+x)) 100 = 7066418210069101217302940245883119690336006777070489983673929765 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 45 1337388945343942912 29 690 (fun _ => (645,84561290617129172992))) (500+x)) (400+x)) 100 = 982648765132793655347372860909043640844349661462310086652265804 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 45 1337388945343942912 29 690 (fun _ => (645,84561290617129172992))) (1000+x)) 100 = 107844848537127938808822360230748854736240268351886649672063559 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 45 1337388945343942912 29 690 (fun _ => (645,84561290617129172992))) (1000+x)) (100+x)) 100 = 9287118583306196340581470787703210643980968020176629990010409 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 45 1337388945343942912 29 690 (fun _ => (645,84561290617129172992))) (1000+x)) (200+x)) 100 = 625394298387407955699870442448002993409470253986134776912833 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 45 1337388945343942912 29 690 (fun _ => (645,84561290617129172992))) (1000+x)) (300+x)) 100 = 32917564031601896241273704679298135049087006179693620445955 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 45 1337388945343942912 29 690 (fun _ => (645,84561290617129172992))) (1000+x)) (400+x)) 100 = 1353945969629891400603624557097629548623986931389679348402 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 45 1337388945343942912 29 690 (fun _ => (645,84561290617129172992))) (1500+x)) 100 = 43509793324501237215488172044173712367602407462202015615 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 45 1337388945343942912 29 690 (fun _ => (645,84561290617129172992))) (1500+x)) (100+x)) 100 = 1092196231281972082352782560486299876352651520563282705 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 45 1337388945343942912 29 690 (fun _ => (645,84561290617129172992))) (1500+x)) (200+x)) 100 = 21412204810713061134635159118036836901973659308365228 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 45 1337388945343942912 29 690 (fun _ => (645,84561290617129172992))) (1500+x)) (300+x)) 100 = 327787038304278550031226189160385279266215067179899 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 45 1337388945343942912 29 690 (fun _ => (645,84561290617129172992))) (1500+x)) (400+x)) 100 = 3917583695394016520441766665386436578195777168384 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial45_28_29
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial46_27_27
private theorem trial0 : blockTotal (blockTerm 46 103283393593330679808 630) 126 = 2479252606544777148789854516810 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 46 103283393593330679808 630) (126+x)) 126 = 35936045626013202402429874195109 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 46 103283393593330679808 630) (252+x)) 126 = 351043002389284076754461803816016 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 46 103283393593330679808 630) (378+x)) 126 = 2072417422691627061396768058616730 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 46 103283393593330679808 630) (504+x)) 126 = 3169137417222092918267695443108734 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 46 1383505805528216832 27 674 (fun _ => (630,103283393593330679808))) (0+x)) 100 = 111761363478983706348352925513246192706860825356239973508544 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 46 1383505805528216832 27 674 (fun _ => (630,103283393593330679808))) (0+x)) (100+x)) 100 = 1491248943682735682472631850307098100516758162758277325192957 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 46 1383505805528216832 27 674 (fun _ => (630,103283393593330679808))) (0+x)) (200+x)) 100 = 15967885240719665594330459397551410823513264172036990656080463 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 46 1383505805528216832 27 674 (fun _ => (630,103283393593330679808))) (0+x)) (300+x)) 100 = 139589979319380958720733303070150705593915896180770656560721119 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 46 1383505805528216832 27 674 (fun _ => (630,103283393593330679808))) (0+x)) (400+x)) 100 = 1032609368448264709022885813902912360742500024250290046833608912 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 46 1383505805528216832 27 674 (fun _ => (630,103283393593330679808))) (500+x)) 100 = 7131494937187257771772705072870312199945389112702025229999960842 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 46 1383505805528216832 27 674 (fun _ => (630,103283393593330679808))) (500+x)) (100+x)) 100 = 53140804504250341663363423983836757470071518544489987229993828241 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 46 1383505805528216832 27 674 (fun _ => (630,103283393593330679808))) (500+x)) (200+x)) 100 = 30880177371714077449022124878572296815136342589799804162685168882 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 46 1383505805528216832 27 674 (fun _ => (630,103283393593330679808))) (500+x)) (300+x)) 100 = 5252318106903068546329110759969449932283120936828310880876661790 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 46 1383505805528216832 27 674 (fun _ => (630,103283393593330679808))) (500+x)) (400+x)) 100 = 695542858753378188820886026361059490292739599354386185813240225 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 46 1383505805528216832 27 674 (fun _ => (630,103283393593330679808))) (1000+x)) 100 = 72696604990576056596779237574593487976074911036420197350570586 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 46 1383505805528216832 27 674 (fun _ => (630,103283393593330679808))) (1000+x)) (100+x)) 100 = 5960021928404131085056759193860269882175619832213562471588181 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 46 1383505805528216832 27 674 (fun _ => (630,103283393593330679808))) (1000+x)) (200+x)) 100 = 382058266155651717171245397970782040215610101342268370673769 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 46 1383505805528216832 27 674 (fun _ => (630,103283393593330679808))) (1000+x)) (300+x)) 100 = 19142144703545412275063694971562042843120166880364085529039 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 46 1383505805528216832 27 674 (fun _ => (630,103283393593330679808))) (1000+x)) (400+x)) 100 = 749434222410371907603941916781842737274574457281316385763 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 46 1383505805528216832 27 674 (fun _ => (630,103283393593330679808))) (1500+x)) 100 = 22922998679598402913720187309235663573126848239093565663 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 46 1383505805528216832 27 674 (fun _ => (630,103283393593330679808))) (1500+x)) (100+x)) 100 = 547672406794016303010910611596631865826250681897756711 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 46 1383505805528216832 27 674 (fun _ => (630,103283393593330679808))) (1500+x)) (200+x)) 100 = 10218839605178576908561011608295432648921963324827163 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 46 1383505805528216832 27 674 (fun _ => (630,103283393593330679808))) (1500+x)) (300+x)) 100 = 148880202555196580841101024474065934309182200442431 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 46 1383505805528216832 27 674 (fun _ => (630,103283393593330679808))) (1500+x)) (400+x)) 100 = 1693379156032401885997438988353054715074444253691 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial46_27_27
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial46_28_29
private theorem trial0 : blockTotal (blockTerm 46 84561290617129172992 640) 128 = 2600974512432134331921448555224 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 46 84561290617129172992 640) (128+x)) 128 = 38998648925700374448937432404412 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 46 84561290617129172992 640) (256+x)) 128 = 389001564249471236957258440542408 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 46 84561290617129172992 640) (384+x)) 128 = 2277003875191489762446126875585953 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 46 84561290617129172992 640) (512+x)) 128 = 3094340296350035293512121060876020 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 46 1291272085159668992 29 684 (fun _ => (640,84561290617129172992))) (0+x)) 100 = 96425927587540022897451155859361499136659805475202106682067 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 46 1291272085159668992 29 684 (fun _ => (640,84561290617129172992))) (0+x)) (100+x)) 100 = 1309606233351950347591361541723536615635714280269005936187920 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 46 1291272085159668992 29 684 (fun _ => (640,84561290617129172992))) (0+x)) (200+x)) 100 = 14241132920427221651751887854550282885735134761990252091883975 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 46 1291272085159668992 29 684 (fun _ => (640,84561290617129172992))) (0+x)) (300+x)) 100 = 125988672407356630776732852388238155224915787668185601855168119 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 46 1291272085159668992 29 684 (fun _ => (640,84561290617129172992))) (0+x)) (400+x)) 100 = 936937475542326702601339977002915713085945864272952972047891652 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 46 1291272085159668992 29 684 (fun _ => (640,84561290617129172992))) (500+x)) 100 = 6385186213828506849264902489034845572986235461409468506259143758 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 46 1291272085159668992 29 684 (fun _ => (640,84561290617129172992))) (500+x)) (100+x)) 100 = 49977571177797477543185435178831173411092760792589582471446201902 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 46 1291272085159668992 29 684 (fun _ => (640,84561290617129172992))) (500+x)) (200+x)) 100 = 34157313849022923660266850277400471891039674867036463338594898353 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 46 1291272085159668992 29 684 (fun _ => (640,84561290617129172992))) (500+x)) (300+x)) 100 = 5842530020884606652542823927269535851268306444328262249615009095 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 46 1291272085159668992 29 684 (fun _ => (640,84561290617129172992))) (500+x)) (400+x)) 100 = 773772313932943823537861368150333388881510925893699214566640004 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 46 1291272085159668992 29 684 (fun _ => (640,84561290617129172992))) (1000+x)) 100 = 80867831229775519154643057593619726132954955958183518019828307 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 46 1291272085159668992 29 684 (fun _ => (640,84561290617129172992))) (1000+x)) (100+x)) 100 = 6629869115421235198554348737542641385619912649485898411434661 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 46 1291272085159668992 29 684 (fun _ => (640,84561290617129172992))) (1000+x)) (200+x)) 100 = 424997275471211730509552372006356888059771498468764616076797 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 46 1291272085159668992 29 684 (fun _ => (640,84561290617129172992))) (1000+x)) (300+x)) 100 = 21293501419485053988370693847651333674507642678541714305917 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 46 1291272085159668992 29 684 (fun _ => (640,84561290617129172992))) (1000+x)) (400+x)) 100 = 833661990498031233788892667153630307461557508618478025505 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 46 1291272085159668992 29 684 (fun _ => (640,84561290617129172992))) (1500+x)) 100 = 25499279469080878290223837346388860365977938767202391143 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 46 1291272085159668992 29 684 (fun _ => (640,84561290617129172992))) (1500+x)) (100+x)) 100 = 609224471529233813295752689483246806508796542298144593 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 46 1291272085159668992 29 684 (fun _ => (640,84561290617129172992))) (1500+x)) (200+x)) 100 = 11367319369706268885917525252939865548152398190852043 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 46 1291272085159668992 29 684 (fun _ => (640,84561290617129172992))) (1500+x)) (300+x)) 100 = 165612620962935827237654843042792093173961483314823 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 46 1291272085159668992 29 684 (fun _ => (640,84561290617129172992))) (1500+x)) (400+x)) 100 = 1883695450514397958642424286806596777169231642499 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial46_28_29
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLowerPack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries_Bands {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def trial45_27_27 : Quote := ⟨45,27,27,1429622665712490752,235466023505406658,680,358,67,103283393593330679808⟩
theorem trial45_27_27_ok : Good trial45_27_27 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Bands (q:=trial45_27_27) (h:=635) (by decide +kernel) Acc.RowsLowerOrders.trial45_27_27.trialOK_here Acc.RowsLowerOrders.trial45_27_27.pricing⟩

def trial45_28_29 : Quote := ⟨45,28,29,1337388945343942912,235148094801558076,690,350,69,84561290617129172992⟩
theorem trial45_28_29_ok : Good trial45_28_29 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Bands (q:=trial45_28_29) (h:=645) (by decide +kernel) Acc.RowsLowerOrders.trial45_28_29.trialOK_here Acc.RowsLowerOrders.trial45_28_29.pricing⟩

def trial46_27_27 : Quote := ⟨46,27,27,1383505805528216832,226826968066428467,674,358,66,103283393593330679808⟩
theorem trial46_27_27_ok : Good trial46_27_27 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Bands (q:=trial46_27_27) (h:=630) (by decide +kernel) Acc.RowsLowerOrders.trial46_27_27.trialOK_here Acc.RowsLowerOrders.trial46_27_27.pricing⟩

def trial46_28_29 : Quote := ⟨46,28,29,1291272085159668992,226674379175153181,684,350,68,84561290617129172992⟩
theorem trial46_28_29_ok : Good trial46_28_29 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Bands (q:=trial46_28_29) (h:=640) (by decide +kernel) Acc.RowsLowerOrders.trial46_28_29.trialOK_here Acc.RowsLowerOrders.trial46_28_29.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLowerPack

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLower
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Rows60Rapid Rows60Pack Rows40Pack Rows34Pack RowsLowerPack
set_option maxHeartbeats 65000000
set_option maxRecDepth 60000
set_option Elab.async false
variable {p : Parameters} {s i j : ℕ}

private theorem radius_next_step_Bands {r s j : ℕ} (h : ¬radius s j ≤ 25*r) :
    25*(r+1) ≤ radius s j := by
  unfold radius at h ⊢
  omega

private def b27x58 : Policy := ⟨58,28,12800,32,1250,974,704⟩
private theorem b27x58_facts : Facts b27x58 := facts (by decide +kernel)
private theorem b27x58_15725 : Region b27x58 trial45_28_29 27 15725 18400 67 := by decide +kernel
private theorem b27x58_18425 : Region b27x58 trial45_27_27 27 18425 24275 67 := by decide +kernel

private theorem b27x58_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 58 ≤ i-j) (hD : i-j ≤ 67)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx18400 : radius s j ≤ 18400
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x58_facts trial45_28_29_ok b27x58_15725 (by decide +kernel) hii hi
      hr hx18400
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x58_facts trial45_27_27_ok b27x58_18425 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=736) hx18400) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x68 : Policy := ⟨68,28,12800,46,1250,1422,1012⟩
private theorem b27x68_facts : Facts b27x68 := facts (by decide +kernel)
private theorem b27x68_15725 : Region b27x68 trial45_27_27 27 15725 16475 81 := by decide +kernel
private theorem b27x68_16500 : Region b27x68 trial45_27_27 27 16500 18600 81 := by decide +kernel
private theorem b27x68_18625 : Region b27x68 trial45_27_27 27 18625 24275 81 := by decide +kernel

private theorem b27x68_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 68 ≤ i-j) (hD : i-j ≤ 81)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16475 : radius s j ≤ 16475
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x68_facts trial45_27_27_ok b27x68_15725 (by decide +kernel) hii hi
      hr hx16475
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18600 : radius s j ≤ 18600
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x68_facts trial45_27_27_ok b27x68_16500 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=659) hx16475) hx18600
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x68_facts trial45_27_27_ok b27x68_18625 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=744) hx18600) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x82 : Policy := ⟨82,28,12800,67,1250,2094,1474⟩
private theorem b27x82_facts : Facts b27x82 := facts (by decide +kernel)
private theorem b27x82_15725 : Region b27x82 trial45_27_27 27 15725 16425 91 := by decide +kernel
private theorem b27x82_16450 : Region b27x82 trial45_27_27 27 16450 18025 91 := by decide +kernel
private theorem b27x82_18050 : Region b27x82 trial45_27_27 27 18050 21700 91 := by decide +kernel
private theorem b27x82_21725 : Region b27x82 trial45_27_27 27 21725 24275 91 := by decide +kernel

private theorem b27x82_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 82 ≤ i-j) (hD : i-j ≤ 91)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16425 : radius s j ≤ 16425
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x82_facts trial45_27_27_ok b27x82_15725 (by decide +kernel) hii hi
      hr hx16425
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18025 : radius s j ≤ 18025
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x82_facts trial45_27_27_ok b27x82_16450 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=657) hx16425) hx18025
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx21700 : radius s j ≤ 21700
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x82_facts trial45_27_27_ok b27x82_18050 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=721) hx18025) hx21700
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x82_facts trial45_27_27_ok b27x82_21725 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=868) hx21700) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x92 : Policy := ⟨92,28,12800,78,1250,2446,1716⟩
private theorem b27x92_facts : Facts b27x92 := facts (by decide +kernel)
private theorem b27x92_15725 : Region b27x92 trial45_27_27 27 15725 15800 96 := by decide +kernel
private theorem b27x92_15825 : Region b27x92 trial45_27_27 27 15825 15975 96 := by decide +kernel
private theorem b27x92_16000 : Region b27x92 trial45_27_27 27 16000 16325 96 := by decide +kernel
private theorem b27x92_16350 : Region b27x92 trial45_27_27 27 16350 16975 96 := by decide +kernel
private theorem b27x92_17000 : Region b27x92 trial45_27_27 27 17000 18225 96 := by decide +kernel
private theorem b27x92_18250 : Region b27x92 trial45_27_27 27 18250 20625 96 := by decide +kernel
private theorem b27x92_20650 : Region b27x92 trial45_27_27 27 20650 24275 96 := by decide +kernel

private theorem b27x92_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 92 ≤ i-j) (hD : i-j ≤ 96)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx15800 : radius s j ≤ 15800
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x92_facts trial45_27_27_ok b27x92_15725 (by decide +kernel) hii hi
      hr hx15800
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx15975 : radius s j ≤ 15975
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x92_facts trial45_27_27_ok b27x92_15825 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=632) hx15800) hx15975
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16325 : radius s j ≤ 16325
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x92_facts trial45_27_27_ok b27x92_16000 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=639) hx15975) hx16325
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16975 : radius s j ≤ 16975
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x92_facts trial45_27_27_ok b27x92_16350 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=653) hx16325) hx16975
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18225 : radius s j ≤ 18225
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x92_facts trial45_27_27_ok b27x92_17000 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=679) hx16975) hx18225
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx20625 : radius s j ≤ 20625
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x92_facts trial45_27_27_ok b27x92_18250 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=729) hx18225) hx20625
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x92_facts trial45_27_27_ok b27x92_20650 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=825) hx20625) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x97 : Policy := ⟨97,28,12800,84,1250,2638,1848⟩
private theorem b27x97_facts : Facts b27x97 := facts (by decide +kernel)
private theorem b27x97_15725 : Region b27x97 trial46_27_27 27 15725 16125 100 := by decide +kernel
private theorem b27x97_16150 : Region b27x97 trial46_27_27 27 16150 16950 100 := by decide +kernel
private theorem b27x97_16975 : Region b27x97 trial46_27_27 27 16975 18475 100 := by decide +kernel
private theorem b27x97_18500 : Region b27x97 trial46_27_27 27 18500 21325 100 := by decide +kernel
private theorem b27x97_21350 : Region b27x97 trial46_27_27 27 21350 24275 100 := by decide +kernel

private theorem b27x97_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 97 ≤ i-j) (hD : i-j ≤ 100)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16125 : radius s j ≤ 16125
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x97_facts trial46_27_27_ok b27x97_15725 (by decide +kernel) hii hi
      hr hx16125
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16950 : radius s j ≤ 16950
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x97_facts trial46_27_27_ok b27x97_16150 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=645) hx16125) hx16950
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18475 : radius s j ≤ 18475
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x97_facts trial46_27_27_ok b27x97_16975 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=678) hx16950) hx18475
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx21325 : radius s j ≤ 21325
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x97_facts trial46_27_27_ok b27x97_18500 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=739) hx18475) hx21325
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x97_facts trial46_27_27_ok b27x97_21350 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=853) hx21325) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x101 : Policy := ⟨101,28,12800,88,1250,2766,1936⟩
private theorem b27x101_facts : Facts b27x101 := facts (by decide +kernel)
private theorem b27x101_15750 : Region b27x101 brief48_27_24 27 15750 18550 102 := by decide +kernel
private theorem b27x101_18575 : Region b27x101 brief48_27_24 27 18575 24275 102 := by decide +kernel

private theorem b27x101_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 101 ≤ i-j) (hD : i-j ≤ 102)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hj' : 110 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15750 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx18550 : radius s j ≤ 18550
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x101_facts brief48_27_24_ok b27x101_15750 (by decide +kernel) hii hi
      hr hx18550
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x101_facts brief48_27_24_ok b27x101_18575 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=742) hx18550) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x103 : Policy := ⟨103,28,12800,90,1250,2830,1980⟩
private theorem b27x103_facts : Facts b27x103 := facts (by decide +kernel)
private theorem b27x103_15800 : Region b27x103 lower49_27 27 15800 16925 109 := by decide +kernel
private theorem b27x103_16950 : Region b27x103 lower49_27 27 16950 19825 109 := by decide +kernel
private theorem b27x103_19850 : Region b27x103 lower49_27 27 19850 24275 109 := by decide +kernel

private theorem b27x103_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 103 ≤ i-j) (hD : i-j ≤ 109)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hj' : 112 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 112 by omega) (show j+1 ≤ 112 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15800 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16925 : radius s j ≤ 16925
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x103_facts lower49_27_ok b27x103_15800 (by decide +kernel) hii hi
      hr hx16925
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19825 : radius s j ≤ 19825
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x103_facts lower49_27_ok b27x103_16950 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=677) hx16925) hx19825
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x103_facts lower49_27_ok b27x103_19850 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=793) hx19825) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x110 : Policy := ⟨110,28,12800,98,1250,3086,2156⟩
private theorem b27x110_facts : Facts b27x110 := facts (by decide +kernel)
private theorem b27x110_15950 : Region b27x110 lower52_27 27 15950 17075 120 := by decide +kernel
private theorem b27x110_17100 : Region b27x110 lower52_27 27 17100 19900 120 := by decide +kernel
private theorem b27x110_19925 : Region b27x110 lower52_27 27 19925 24275 120 := by decide +kernel

private theorem b27x110_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 110 ≤ i-j) (hD : i-j ≤ 120)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hj' : 118 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 118 by omega) (show j+1 ≤ 118 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15950 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17075 : radius s j ≤ 17075
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x110_facts lower52_27_ok b27x110_15950 (by decide +kernel) hii hi
      hr hx17075
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19900 : radius s j ≤ 19900
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x110_facts lower52_27_ok b27x110_17100 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=683) hx17075) hx19900
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x110_facts lower52_27_ok b27x110_19925 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=796) hx19900) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x121 : Policy := ⟨121,28,12800,111,1250,3502,2442⟩
private theorem b27x121_facts : Facts b27x121 := facts (by decide +kernel)
private theorem b27x121_16225 : Region b27x121 high579 27 16225 20025 127 := by decide +kernel
private theorem b27x121_20050 : Region b27x121 high579 27 20050 24275 127 := by decide +kernel

private theorem b27x121_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 121 ≤ i-j) (hD : i-j ≤ 127)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hj' : 129 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 129 by omega) (show j+1 ≤ 129 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16225 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx20025 : radius s j ≤ 20025
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x121_facts high579_ok b27x121_16225 (by decide +kernel) hii hi
      hr hx20025
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x121_facts high579_ok b27x121_20050 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=801) hx20025) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x128 : Policy := ⟨128,28,12800,119,1250,3758,2618⟩
private theorem b27x128_facts : Facts b27x128 := facts (by decide +kernel)
private theorem b27x128_16375 : Region b27x128 lower60_30 27 16375 18225 138 := by decide +kernel
private theorem b27x128_18250 : Region b27x128 lower60_30 27 18250 22525 138 := by decide +kernel
private theorem b27x128_22550 : Region b27x128 high589 27 22550 24275 138 := by decide +kernel

private theorem b27x128_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 128 ≤ i-j) (hD : i-j ≤ 138)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hj' : 135 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 135 by omega) (show j+1 ≤ 135 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16375 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx18225 : radius s j ≤ 18225
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x128_facts lower60_30_ok b27x128_16375 (by decide +kernel) hii hi
      hr hx18225
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx22525 : radius s j ≤ 22525
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x128_facts lower60_30_ok b27x128_18250 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=729) hx18225) hx22525
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x128_facts high589_ok b27x128_22550 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=901) hx22525) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x139 : Policy := ⟨139,28,12800,131,1250,4142,2882⟩
private theorem b27x139_facts : Facts b27x139 := facts (by decide +kernel)
private theorem b27x139_16650 : Region b27x139 lower65_30 27 16650 20000 146 := by decide +kernel
private theorem b27x139_20025 : Region b27x139 high639 27 20025 24275 146 := by decide +kernel

private theorem b27x139_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 139 ≤ i-j) (hD : i-j ≤ 146)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hj' : 146 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 146 by omega) (show j+1 ≤ 146 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16650 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx20000 : radius s j ≤ 20000
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x139_facts lower65_30_ok b27x139_16650 (by decide +kernel) hii hi
      hr hx20000
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x139_facts high639_ok b27x139_20025 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=800) hx20000) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b27x147 : Policy := ⟨147,28,12800,140,1250,4430,3080⟩
private theorem b27x147_facts : Facts b27x147 := facts (by decide +kernel)
private theorem b27x147_16825 : Region b27x147 high992 27 16825 17475 165 := by decide +kernel
private theorem b27x147_17500 : Region b27x147 high992 27 17500 19225 165 := by decide +kernel
private theorem b27x147_19250 : Region b27x147 high992 27 19250 24275 165 := by decide +kernel

private theorem b27x147_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 147 ≤ i-j) (hD : i-j ≤ 165)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  have hj' : 153 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 153 by omega) (show j+1 ≤ 153 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16825 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17475 : radius s j ≤ 17475
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x147_facts high992_ok b27x147_16825 (by decide +kernel) hii hi
      hr hx17475
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19225 : radius s j ≤ 19225
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x147_facts high992_ok b27x147_17500 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=699) hx17475) hx19225
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) (m0:=45) hp b27x147_facts high992_ok b27x147_19250 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=769) hx19225) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

theorem grid27 (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 58 ≤ i-j) (hD : i-j ≤ 165)
    (hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 27 45) : False := by
  by_cases h67 : i-j ≤ 67
  · exact b27x58_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h81 : i-j ≤ 81
  · exact b27x68_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h91 : i-j ≤ 91
  · exact b27x82_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h96 : i-j ≤ 96
  · exact b27x92_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h100 : i-j ≤ 100
  · exact b27x97_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h102 : i-j ≤ 102
  · exact b27x101_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h109 : i-j ≤ 109
  · exact b27x103_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h120 : i-j ≤ 120
  · exact b27x110_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h127 : i-j ≤ 127
  · exact b27x121_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h138 : i-j ≤ 138
  · exact b27x128_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h146 : i-j ≤ 146
  · exact b27x139_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  exact b27x147_reject hp hs hS hj hJ (by omega) (by omega) hm hn


private def b28x58 : Policy := ⟨58,29,11600,33,1380,907,627⟩
private theorem b28x58_facts : Facts b28x58 := facts (by decide +kernel)
private theorem b28x58_15725 : Region b28x58 trial45_28_29 28 15725 19200 67 := by decide +kernel
private theorem b28x58_19225 : Region b28x58 trial45_28_29 28 19225 24275 67 := by decide +kernel

private theorem b28x58_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 58 ≤ i-j) (hD : i-j ≤ 67)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx19200 : radius s j ≤ 19200
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x58_facts trial45_28_29_ok b28x58_15725 (by decide +kernel) hii hi
      hr hx19200
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x58_facts trial45_28_29_ok b28x58_19225 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=768) hx19200) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b28x68 : Policy := ⟨68,29,11600,50,1380,1400,950⟩
private theorem b28x68_facts : Facts b28x68 := facts (by decide +kernel)
private theorem b28x68_15725 : Region b28x68 trial45_28_29 28 15725 16550 83 := by decide +kernel
private theorem b28x68_16575 : Region b28x68 trial45_28_29 28 16575 18775 83 := by decide +kernel
private theorem b28x68_18800 : Region b28x68 trial45_28_29 28 18800 24275 83 := by decide +kernel

private theorem b28x68_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 68 ≤ i-j) (hD : i-j ≤ 83)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16550 : radius s j ≤ 16550
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x68_facts trial45_28_29_ok b28x68_15725 (by decide +kernel) hii hi
      hr hx16550
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18775 : radius s j ≤ 18775
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x68_facts trial45_28_29_ok b28x68_16575 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=662) hx16550) hx18775
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x68_facts trial45_28_29_ok b28x68_18800 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=751) hx18775) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b28x84 : Policy := ⟨84,29,11600,80,1380,2270,1520⟩
private theorem b28x84_facts : Facts b28x84 := facts (by decide +kernel)
private theorem b28x84_15725 : Region b28x84 trial45_28_29 28 15725 16050 95 := by decide +kernel
private theorem b28x84_16075 : Region b28x84 trial45_28_29 28 16075 16725 95 := by decide +kernel
private theorem b28x84_16750 : Region b28x84 trial45_28_29 28 16750 18075 95 := by decide +kernel
private theorem b28x84_18100 : Region b28x84 trial45_28_29 28 18100 20775 95 := by decide +kernel
private theorem b28x84_20800 : Region b28x84 trial45_28_29 28 20800 24275 95 := by decide +kernel

private theorem b28x84_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 84 ≤ i-j) (hD : i-j ≤ 95)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16050 : radius s j ≤ 16050
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x84_facts trial45_28_29_ok b28x84_15725 (by decide +kernel) hii hi
      hr hx16050
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16725 : radius s j ≤ 16725
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x84_facts trial45_28_29_ok b28x84_16075 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=642) hx16050) hx16725
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18075 : radius s j ≤ 18075
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x84_facts trial45_28_29_ok b28x84_16750 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=669) hx16725) hx18075
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx20775 : radius s j ≤ 20775
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x84_facts trial45_28_29_ok b28x84_18100 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=723) hx18075) hx20775
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x84_facts trial45_28_29_ok b28x84_20800 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=831) hx20775) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b28x96 : Policy := ⟨96,29,11600,96,1380,2734,1824⟩
private theorem b28x96_facts : Facts b28x96 := facts (by decide +kernel)
private theorem b28x96_15725 : Region b28x96 trial46_28_29 28 15725 17100 99 := by decide +kernel
private theorem b28x96_17125 : Region b28x96 trial46_28_29 28 17125 19800 99 := by decide +kernel
private theorem b28x96_19825 : Region b28x96 trial46_28_29 28 19825 24275 99 := by decide +kernel

private theorem b28x96_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 96 ≤ i-j) (hD : i-j ≤ 99)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17100 : radius s j ≤ 17100
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x96_facts trial46_28_29_ok b28x96_15725 (by decide +kernel) hii hi
      hr hx17100
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19800 : radius s j ≤ 19800
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x96_facts trial46_28_29_ok b28x96_17125 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=684) hx17100) hx19800
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x96_facts trial46_28_29_ok b28x96_19825 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=792) hx19800) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b28x100 : Policy := ⟨100,29,11600,101,1380,2879,1919⟩
private theorem b28x100_facts : Facts b28x100 := facts (by decide +kernel)
private theorem b28x100_15775 : Region b28x100 lower48_28 28 15775 17075 106 := by decide +kernel
private theorem b28x100_17100 : Region b28x100 lower48_28 28 17100 20475 106 := by decide +kernel
private theorem b28x100_20500 : Region b28x100 lower48_28 28 20500 24275 106 := by decide +kernel

private theorem b28x100_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 100 ≤ i-j) (hD : i-j ≤ 106)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  have hj' : 111 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 111 by omega) (show j+1 ≤ 111 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15775 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17075 : radius s j ≤ 17075
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x100_facts lower48_28_ok b28x100_15775 (by decide +kernel) hii hi
      hr hx17075
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx20475 : radius s j ≤ 20475
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x100_facts lower48_28_ok b28x100_17100 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=683) hx17075) hx20475
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x100_facts lower48_28_ok b28x100_20500 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=819) hx20475) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b28x107 : Policy := ⟨107,29,11600,110,1380,3140,2090⟩
private theorem b28x107_facts : Facts b28x107 := facts (by decide +kernel)
private theorem b28x107_15925 : Region b28x107 lower51_29 28 15925 18650 113 := by decide +kernel
private theorem b28x107_18675 : Region b28x107 lower51_29 28 18675 24275 113 := by decide +kernel

private theorem b28x107_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 107 ≤ i-j) (hD : i-j ≤ 113)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  have hj' : 117 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 117 by omega) (show j+1 ≤ 117 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15925 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx18650 : radius s j ≤ 18650
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x107_facts lower51_29_ok b28x107_15925 (by decide +kernel) hii hi
      hr hx18650
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x107_facts lower51_29_ok b28x107_18675 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=746) hx18650) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b28x114 : Policy := ⟨114,29,11600,119,1380,3401,2261⟩
private theorem b28x114_facts : Facts b28x114 := facts (by decide +kernel)
private theorem b28x114_16100 : Region b28x114 high990 28 16100 17450 127 := by decide +kernel
private theorem b28x114_17475 : Region b28x114 high990 28 17475 21425 127 := by decide +kernel
private theorem b28x114_21450 : Region b28x114 high990 28 21450 24275 127 := by decide +kernel

private theorem b28x114_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 114 ≤ i-j) (hD : i-j ≤ 127)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  have hj' : 124 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 124 by omega) (show j+1 ≤ 124 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16100 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17450 : radius s j ≤ 17450
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x114_facts high990_ok b28x114_16100 (by decide +kernel) hii hi
      hr hx17450
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx21425 : radius s j ≤ 21425
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x114_facts high990_ok b28x114_17475 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=698) hx17450) hx21425
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x114_facts high990_ok b28x114_21450 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=857) hx21425) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b28x128 : Policy := ⟨128,29,11600,138,1380,3952,2622⟩
private theorem b28x128_facts : Facts b28x128 := facts (by decide +kernel)
private theorem b28x128_16425 : Region b28x128 lower60_30 28 16425 19825 138 := by decide +kernel
private theorem b28x128_19850 : Region b28x128 lower60_30 28 19850 24275 138 := by decide +kernel

private theorem b28x128_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 128 ≤ i-j) (hD : i-j ≤ 138)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  have hj' : 137 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 137 by omega) (show j+1 ≤ 137 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16425 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx19825 : radius s j ≤ 19825
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x128_facts lower60_30_ok b28x128_16425 (by decide +kernel) hii hi
      hr hx19825
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x128_facts lower60_30_ok b28x128_19850 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=793) hx19825) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b28x139 : Policy := ⟨139,29,11600,152,1380,4358,2888⟩
private theorem b28x139_facts : Facts b28x139 := facts (by decide +kernel)
private theorem b28x139_16675 : Region b28x139 lower65_30 28 16675 19850 149 := by decide +kernel
private theorem b28x139_19875 : Region b28x139 lower65_30 28 19875 24275 149 := by decide +kernel

private theorem b28x139_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 139 ≤ i-j) (hD : i-j ≤ 149)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  have hj' : 147 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 147 by omega) (show j+1 ≤ 147 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16675 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx19850 : radius s j ≤ 19850
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x139_facts lower65_30_ok b28x139_16675 (by decide +kernel) hii hi
      hr hx19850
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x139_facts lower65_30_ok b28x139_19875 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=794) hx19850) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b28x150 : Policy := ⟨150,29,11600,167,1380,4793,3173⟩
private theorem b28x150_facts : Facts b28x150 := facts (by decide +kernel)
private theorem b28x150_16925 : Region b28x150 high709 28 16925 17450 165 := by decide +kernel
private theorem b28x150_17475 : Region b28x150 high709 28 17475 19425 165 := by decide +kernel
private theorem b28x150_19450 : Region b28x150 high709 28 19450 24275 165 := by decide +kernel

private theorem b28x150_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 150 ≤ i-j) (hD : i-j ≤ 165)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  have hj' : 157 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 157 by omega) (show j+1 ≤ 157 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16925 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17450 : radius s j ≤ 17450
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x150_facts high709_ok b28x150_16925 (by decide +kernel) hii hi
      hr hx17450
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19425 : radius s j ≤ 19425
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x150_facts high709_ok b28x150_17475 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=698) hx17450) hx19425
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) (m0:=45) hp b28x150_facts high709_ok b28x150_19450 (by decide +kernel) hii hi
      (radius_next_step_Bands (r:=777) hx19425) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

theorem grid28 (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 58 ≤ i-j) (hD : i-j ≤ 165)
    (hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 28 45) : False := by
  by_cases h67 : i-j ≤ 67
  · exact b28x58_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h83 : i-j ≤ 83
  · exact b28x68_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h95 : i-j ≤ 95
  · exact b28x84_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h99 : i-j ≤ 99
  · exact b28x96_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h106 : i-j ≤ 106
  · exact b28x100_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h113 : i-j ≤ 113
  · exact b28x107_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h127 : i-j ≤ 127
  · exact b28x114_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h138 : i-j ≤ 138
  · exact b28x128_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h149 : i-j ≤ 149
  · exact b28x139_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  exact b28x150_reject hp hs hS hj hJ (by omega) (by omega) hm hn


open FineGate.Force.Curved.CutBills

/-- Exclusion on the actual real-valued candidate, prior to any price rounding.
The last two hypotheses are established by the CP77 gap estimate. -/
theorem exclude_low45 {T : ℝ → ℝ} {t x q U : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t x)
    (ho : Reach T (R (p.fit T)) x q)
    (hc : Candidate T (R (p.fit T)) x q U) (ha : x ∈ Ico (13:ℝ) 20)
    (hr : R (p.fit T) U ∈ Ico (0.27:ℝ) 0.29)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hu : q < goal x (R (p.fit T) x))
    (hg : 4.5 ≤ U-leftSignal T (x+q)) (hD : 1.45 ≤ U-(x+q)) : False := by
  have hq' : 1.2 < q := by linarith only [hq.1]
  let s := ⌊4*(x-10)⌋₊
  have hs : 12 ≤ s := by
    apply Nat.le_floor
    norm_num
    linarith only [ha.1]
  have he : x ∈ Icc (centerLo s) (centerHi s) := by
    have h := Nat.floor_le (show 0 ≤ 4*(x-10) by linarith only [ha.1])
    have h' := Nat.lt_floor_add_one (4*(x-10))
    unfold centerHi centerLo s
    constructor <;> linarith only [h,h']
  have hS : s < 40 := by
    have h := he.1
    unfold centerLo at h
    exact_mod_cast (show (s:ℝ) < 40 by linarith only [h,ha.2])
  have h₄ : s < 40 ↔ x < 20 := iff_of_true hS ha.2
  have h₆ : s < 60 ↔ x < 25 := iff_of_true (by omega) (by linarith only [ha.2])
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq' hu
  obtain ⟨m,M,β,ξ,c,hc'⟩ := band_select hi he.2
  have hrow := row_code hc' h₄ h₆
  have hn := necessary ht hp hk hi ho (by omega : s < 124) he hc' h₆
    (Rows40.marks hi (by linarith only [ha.1])) hq' hu hc hh (next:=false) (by simp)
  have hv := hh.vCell
  unfold floorV at hv
  have hkl : 27 ≤ k := by
    have h : (26:ℝ) < k := by linarith only [hr.1,hv.2]
    have h' : 26 < k := by exact_mod_cast h
    omega
  have hku : k < 29 := by
    exact_mod_cast (show (k:ℝ) < 29 by linarith only [hr.2,hv.1])
  obtain ⟨_,hJ,hd,hU,_⟩ := early_limits hp hrow hS hkl hn
  have hj : 109 ≤ j := by
    have h := hh.qCell.2
    unfold node at h
    have h' : 108 < j := by exact_mod_cast (show (108:ℝ) < j by linarith only [h,hq.1])
    omega
  have hd' : 58 ≤ i-j := by
    have h := hh.dCell.2
    unfold floorD node at h
    have h' : j + 57 < i := by
      exact_mod_cast (show (j:ℝ)+57 < i by linarith only [h,hD])
    omega
  have hm := (Rows60.exact_price hn.gate (by omega)).1
  have hb := bills (m0:=45) ht hp hk hi ho hc he hh (by omega) (by norm_num; linarith only [hg])
  rcases show k=27 ∨ k=28 by omega with h|h
  · subst k
    exact grid27 hp hs hS hj hJ hd' (by omega) hm hb
  subst k
  exact grid28 hp hs hS hj hJ hd' (by omega) hm hb


theorem exclude_low {T : ℝ → ℝ} {t x q U : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t x)
    (ho : Reach T (R (p.fit T)) x q)
    (hc : Candidate T (R (p.fit T)) x q U) (ha : x ∈ Ico (13:ℝ) 20)
    (hr : R (p.fit T) U ∈ Ico (0.27:ℝ) 0.29)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hu : q < goal x (R (p.fit T) x))
    (hg : 4.6 < U-leftSignal T (x+q)) (hD : 1.72 < U-(x+q)) : False := by
  exact exclude_low45 ht hp hk hi ho hc ha hr hq hu
    (by linarith only [hg]) (by linarith only [hD])

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLower
end

/- End -/
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial44_29_30
private theorem trial0 : blockTotal (blockTerm 44 91147274934564028416 650) 130 = 2496030901212915495025717315441 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 44 91147274934564028416 650) (130+x)) 130 = 38700190055584844315710789586784 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 44 91147274934564028416 650) (260+x)) 130 = 393948540909226367255145567559405 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 44 91147274934564028416 650) (390+x)) 130 = 2319985386754405083666698567263467 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 44 91147274934564028416 650) (520+x)) 130 = 3250486540014066227889508585088912 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,91147274934564028416))) (0+x)) 100 = 89023284992791184180590016200012983814613212470791460361398 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,91147274934564028416))) (0+x)) (100+x)) 100 = 1218208648171025568720338317499277097530585624335259044079675 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,91147274934564028416))) (0+x)) (200+x)) 100 = 13319846881771860778248419718197773843350562363754926607726461 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,91147274934564028416))) (0+x)) (300+x)) 100 = 118068033082869917956667108724205600748128471678485613814695300 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,91147274934564028416))) (0+x)) (400+x)) 100 = 873491971543734476645150695062147817123125520535854166289081378 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,91147274934564028416))) (500+x)) 100 = 5803314729520780975970847190944592034060910069035245300589406715 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,91147274934564028416))) (500+x)) (100+x)) 100 = 46872868614738085540964391953902067142322851416728935276236743700 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,91147274934564028416))) (500+x)) (200+x)) 100 = 50150796676793774842520608416209783441030342674034673912217606763 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,91147274934564028416))) (500+x)) (300+x)) 100 = 9529972594019691629465997422449371655489477224062357197821230370 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,91147274934564028416))) (500+x)) (400+x)) 100 = 1388537560561133095457629232280073437046091095236913354099540755 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,91147274934564028416))) (1000+x)) 100 = 159957820304321036432609604596071919854921012748130612621603450 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,91147274934564028416))) (1000+x)) (100+x)) 100 = 14467928575873583813903018343138664738930857107209239177809160 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,91147274934564028416))) (1000+x)) (200+x)) 100 = 1023442062001577217773163053708802074668558837431555577674039 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,91147274934564028416))) (1000+x)) (300+x)) 100 = 56590793553617598806647399178929006391750615414381226510978 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,91147274934564028416))) (1000+x)) (400+x)) 100 = 2445381520191824522874212259194884039400259444527733890719 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,91147274934564028416))) (1500+x)) 100 = 82561338228050710240840257286041996212705271764012519324 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,91147274934564028416))) (1500+x)) (100+x)) 100 = 2177465892734273704548867880262345364894618231361020960 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,91147274934564028416))) (1500+x)) (200+x)) 100 = 44852739383623968690806856658100123700582245994300378 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,91147274934564028416))) (1500+x)) (300+x)) 100 = 721458636064698680254332126780846547273282258165766 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,91147274934564028416))) (1500+x)) (400+x)) 100 = 9060338256461563730563884158847831371236998005336 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial44_29_30
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial44_30_30
private theorem trial0 : blockTotal (blockTerm 44 98246203048276377600 650) 130 = 2496037708930364650150336295890 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 44 98246203048276377600 650) (130+x)) 130 = 38701942290173757641699944185848 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 44 98246203048276377600 650) (260+x)) 130 = 394240542033158411826384292277966 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 44 98246203048276377600 650) (390+x)) 130 = 2344470199024061735607684064699026 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 44 98246203048276377600 650) (520+x)) 130 = 3444555022274341259814816798136553 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,98246203048276377600))) (0+x)) 100 = 89023284992791184180590016200012983814613212470791460361398 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,98246203048276377600))) (0+x)) (100+x)) 100 = 1218208648171025568720338317499277097530585624335259044079675 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,98246203048276377600))) (0+x)) (200+x)) 100 = 13319846881771860778248419718197773843350562363754926607726461 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,98246203048276377600))) (0+x)) (300+x)) 100 = 118068033082869917956667108724205600748128471678485613814695300 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,98246203048276377600))) (0+x)) (400+x)) 100 = 873491971543734476645150695062147817123125520535854166289081378 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,98246203048276377600))) (500+x)) 100 = 5803314729520780975970847190944592034060910069035245300589406715 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,98246203048276377600))) (500+x)) (100+x)) 100 = 47183267889808781616544136257387556932324865335815465685945157735 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,98246203048276377600))) (500+x)) (200+x)) 100 = 54095390737747326243163937505607672158824025757866983775995535434 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,98246203048276377600))) (500+x)) (300+x)) 100 = 10285144467217010215336269960758901127399245903801581405547668413 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,98246203048276377600))) (500+x)) (400+x)) 100 = 1497075309344669131402343537871904513140995160973892462184595340 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,98246203048276377600))) (1000+x)) 100 = 172422757870677516414189404035349967517632954820952513255708509 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,98246203048276377600))) (1000+x)) (100+x)) 100 = 15594831808549329891010438589847648268079131817514573239271558 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,98246203048276377600))) (1000+x)) (200+x)) 100 = 1103152691012990565468306322223144009531243974665902045165090 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,98246203048276377600))) (1000+x)) (300+x)) 100 = 60998324202320487160361383231117951256393163062174765933071 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,98246203048276377600))) (1000+x)) (400+x)) 100 = 2635838007627017570412663261333279407737880984894832769673 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,98246203048276377600))) (1500+x)) 100 = 88991558046478110557863255986757162834261098998645174391 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,98246203048276377600))) (1500+x)) (100+x)) 100 = 2347055975156802881769186135146792923661837432059032867 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,98246203048276377600))) (1500+x)) (200+x)) 100 = 48346056906035306093358577771973589062191573566706967 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,98246203048276377600))) (1500+x)) (300+x)) 100 = 777648829334103446882138211490987131597228177046689 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,98246203048276377600))) (1500+x)) (400+x)) 100 = 9765995008293955516897654163845488946926452090065 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial44_30_30
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLowerPack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries_End {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def trial44_29_30 : Quote := ⟨44,29,30,1291272085159668992,265007506181955278,696,353,70,91147274934564028416⟩
theorem trial44_29_30_ok : Good trial44_29_30 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_End (q:=trial44_29_30) (h:=650) (by decide +kernel) Acc.RowsLowerOrders.trial44_29_30.trialOK_here Acc.RowsLowerOrders.trial44_29_30.pricing⟩

def trial44_30_30 : Quote := ⟨44,30,30,1291272085159668992,276841966682661066,696,356,70,98246203048276377600⟩
theorem trial44_30_30_ok : Good trial44_30_30 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_End (q:=trial44_30_30) (h:=650) (by decide +kernel) Acc.RowsLowerOrders.trial44_30_30.trialOK_here Acc.RowsLowerOrders.trial44_30_30.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLowerPack
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLower
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Rows60Rapid Rows60Pack Rows40Pack Rows34Pack RowsLowerPack
set_option maxHeartbeats 65000000
set_option maxRecDepth 60000
set_option Elab.async false
variable {p : Parameters} {s i j : ℕ}

private theorem radius_next_step_End {r s j : ℕ} (h : ¬radius s j ≤ 25*r) :
    25*(r+1) ≤ radius s j := by
  unfold radius at h ⊢
  omega


private def b29x50 : Policy := ⟨50,30,8000,35,2000,650,350⟩
private theorem b29x50_facts : Facts b29x50 := facts (by decide +kernel)
private theorem b29x50_15725 : Region b29x50 trial44_29_30 29 15725 19175 55 := by decide +kernel
private theorem b29x50_19200 : Region b29x50 trial44_29_30 29 19200 24275 55 := by decide +kernel

private theorem b29x50_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 50 ≤ i-j) (hD : i-j ≤ 55)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx19175 : radius s j ≤ 19175
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x50_facts trial44_29_30_ok b29x50_15725 (by decide +kernel) hii hi
      hr hx19175
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x50_facts trial44_29_30_ok b29x50_19200 (by decide +kernel) hii hi
      (radius_next_step_End (r:=767) hx19175) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x56 : Policy := ⟨56,30,10400,32,1539,782,512⟩
private theorem b29x56_facts : Facts b29x56 := facts (by decide +kernel)
private theorem b29x56_15725 : Region b29x56 trial44_29_30 29 15725 17625 66 := by decide +kernel
private theorem b29x56_17650 : Region b29x56 trial44_29_30 29 17650 24275 66 := by decide +kernel

private theorem b29x56_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 56 ≤ i-j) (hD : i-j ≤ 66)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17625 : radius s j ≤ 17625
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x56_facts trial44_29_30_ok b29x56_15725 (by decide +kernel) hii hi
      hr hx17625
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x56_facts trial44_29_30_ok b29x56_17650 (by decide +kernel) hii hi
      (radius_next_step_End (r:=705) hx17625) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x67 : Policy := ⟨67,30,10400,54,1539,1354,864⟩
private theorem b29x67_facts : Facts b29x67 := facts (by decide +kernel)
private theorem b29x67_15725 : Region b29x67 trial44_29_30 29 15725 17875 77 := by decide +kernel
private theorem b29x67_17900 : Region b29x67 trial44_29_30 29 17900 24275 77 := by decide +kernel

private theorem b29x67_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 67 ≤ i-j) (hD : i-j ≤ 77)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17875 : radius s j ≤ 17875
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x67_facts trial44_29_30_ok b29x67_15725 (by decide +kernel) hii hi
      hr hx17875
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x67_facts trial44_29_30_ok b29x67_17900 (by decide +kernel) hii hi
      (radius_next_step_End (r:=715) hx17875) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x78 : Policy := ⟨78,30,10400,80,1539,2030,1280⟩
private theorem b29x78_facts : Facts b29x78 := facts (by decide +kernel)
private theorem b29x78_15725 : Region b29x78 trial44_29_30 29 15725 16750 88 := by decide +kernel
private theorem b29x78_16775 : Region b29x78 trial44_29_30 29 16775 19125 88 := by decide +kernel
private theorem b29x78_19150 : Region b29x78 trial44_29_30 29 19150 24275 88 := by decide +kernel

private theorem b29x78_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 78 ≤ i-j) (hD : i-j ≤ 88)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16750 : radius s j ≤ 16750
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x78_facts trial44_29_30_ok b29x78_15725 (by decide +kernel) hii hi
      hr hx16750
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19125 : radius s j ≤ 19125
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x78_facts trial44_29_30_ok b29x78_16775 (by decide +kernel) hii hi
      (radius_next_step_End (r:=670) hx16750) hx19125
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x78_facts trial44_29_30_ok b29x78_19150 (by decide +kernel) hii hi
      (radius_next_step_End (r:=765) hx19125) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x89 : Policy := ⟨89,30,10400,103,1539,2628,1648⟩
private theorem b29x89_facts : Facts b29x89 := facts (by decide +kernel)
private theorem b29x89_15725 : Region b29x89 trial44_29_30 29 15725 16125 94 := by decide +kernel
private theorem b29x89_16150 : Region b29x89 trial44_29_30 29 16150 16925 94 := by decide +kernel
private theorem b29x89_16950 : Region b29x89 trial44_29_30 29 16950 18425 94 := by decide +kernel
private theorem b29x89_18450 : Region b29x89 trial44_29_30 29 18450 21275 94 := by decide +kernel
private theorem b29x89_21300 : Region b29x89 trial44_29_30 29 21300 24275 94 := by decide +kernel

private theorem b29x89_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 89 ≤ i-j) (hD : i-j ≤ 94)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16125 : radius s j ≤ 16125
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x89_facts trial44_29_30_ok b29x89_15725 (by decide +kernel) hii hi
      hr hx16125
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16925 : radius s j ≤ 16925
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x89_facts trial44_29_30_ok b29x89_16150 (by decide +kernel) hii hi
      (radius_next_step_End (r:=645) hx16125) hx16925
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18425 : radius s j ≤ 18425
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x89_facts trial44_29_30_ok b29x89_16950 (by decide +kernel) hii hi
      (radius_next_step_End (r:=677) hx16925) hx18425
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx21275 : radius s j ≤ 21275
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x89_facts trial44_29_30_ok b29x89_18450 (by decide +kernel) hii hi
      (radius_next_step_End (r:=737) hx18425) hx21275
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x89_facts trial44_29_30_ok b29x89_21300 (by decide +kernel) hii hi
      (radius_next_step_End (r:=851) hx21275) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x95 : Policy := ⟨95,30,10400,112,1539,2862,1792⟩
private theorem b29x95_facts : Facts b29x95 := facts (by decide +kernel)
private theorem b29x95_15725 : Region b29x95 trial44_29_30 29 15725 15825 96 := by decide +kernel
private theorem b29x95_15850 : Region b29x95 trial44_29_30 29 15850 16025 96 := by decide +kernel
private theorem b29x95_16050 : Region b29x95 trial44_29_30 29 16050 16375 96 := by decide +kernel
private theorem b29x95_16400 : Region b29x95 trial44_29_30 29 16400 17000 96 := by decide +kernel
private theorem b29x95_17025 : Region b29x95 trial44_29_30 29 17025 18075 96 := by decide +kernel
private theorem b29x95_18100 : Region b29x95 brief46_32_21 29 18100 20900 96 := by decide +kernel
private theorem b29x95_20925 : Region b29x95 brief46_32_21 29 20925 24275 96 := by decide +kernel

private theorem b29x95_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 95 ≤ i-j) (hD : i-j ≤ 96)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx15825 : radius s j ≤ 15825
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x95_facts trial44_29_30_ok b29x95_15725 (by decide +kernel) hii hi
      hr hx15825
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16025 : radius s j ≤ 16025
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x95_facts trial44_29_30_ok b29x95_15850 (by decide +kernel) hii hi
      (radius_next_step_End (r:=633) hx15825) hx16025
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16375 : radius s j ≤ 16375
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x95_facts trial44_29_30_ok b29x95_16050 (by decide +kernel) hii hi
      (radius_next_step_End (r:=641) hx16025) hx16375
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx17000 : radius s j ≤ 17000
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x95_facts trial44_29_30_ok b29x95_16400 (by decide +kernel) hii hi
      (radius_next_step_End (r:=655) hx16375) hx17000
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18075 : radius s j ≤ 18075
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x95_facts trial44_29_30_ok b29x95_17025 (by decide +kernel) hii hi
      (radius_next_step_End (r:=680) hx17000) hx18075
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx20900 : radius s j ≤ 20900
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x95_facts brief46_32_21_ok b29x95_18100 (by decide +kernel) hii hi
      (radius_next_step_End (r:=723) hx18075) hx20900
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x95_facts brief46_32_21_ok b29x95_20925 (by decide +kernel) hii hi
      (radius_next_step_End (r:=836) hx20900) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x97 : Policy := ⟨97,30,10400,115,1539,2940,1840⟩
private theorem b29x97_facts : Facts b29x97 := facts (by decide +kernel)
private theorem b29x97_15750 : Region b29x97 brief47_31_24 29 15750 17900 98 := by decide +kernel
private theorem b29x97_17925 : Region b29x97 brief47_31_24 29 17925 23800 98 := by decide +kernel
private theorem b29x97_23825 : Region b29x97 brief47_31_24 29 23825 24275 98 := by decide +kernel

private theorem b29x97_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 97 ≤ i-j) (hD : i-j ≤ 98)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hj' : 110 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15750 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17900 : radius s j ≤ 17900
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x97_facts brief47_31_24_ok b29x97_15750 (by decide +kernel) hii hi
      hr hx17900
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx23800 : radius s j ≤ 23800
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x97_facts brief47_31_24_ok b29x97_17925 (by decide +kernel) hii hi
      (radius_next_step_End (r:=716) hx17900) hx23800
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x97_facts brief47_31_24_ok b29x97_23825 (by decide +kernel) hii hi
      (radius_next_step_End (r:=952) hx23800) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x99 : Policy := ⟨99,30,10400,118,1539,3018,1888⟩
private theorem b29x99_facts : Facts b29x99 := facts (by decide +kernel)
private theorem b29x99_15800 : Region b29x99 lower48_30 29 15800 17400 105 := by decide +kernel
private theorem b29x99_17425 : Region b29x99 lower48_30 29 17425 21500 105 := by decide +kernel
private theorem b29x99_21525 : Region b29x99 lower48_30 29 21525 24275 105 := by decide +kernel

private theorem b29x99_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 99 ≤ i-j) (hD : i-j ≤ 105)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hj' : 112 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 112 by omega) (show j+1 ≤ 112 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15800 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17400 : radius s j ≤ 17400
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x99_facts lower48_30_ok b29x99_15800 (by decide +kernel) hii hi
      hr hx17400
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx21500 : radius s j ≤ 21500
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x99_facts lower48_30_ok b29x99_17425 (by decide +kernel) hii hi
      (radius_next_step_End (r:=696) hx17400) hx21500
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x99_facts lower48_30_ok b29x99_21525 (by decide +kernel) hii hi
      (radius_next_step_End (r:=860) hx21500) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x106 : Policy := ⟨106,30,10400,129,1539,3304,2064⟩
private theorem b29x106_facts : Facts b29x106 := facts (by decide +kernel)
private theorem b29x106_15950 : Region b29x106 lower51_29 29 15950 16875 119 := by decide +kernel
private theorem b29x106_16900 : Region b29x106 lower51_29 29 16900 19200 119 := by decide +kernel
private theorem b29x106_19225 : Region b29x106 lower51_29 29 19225 24275 119 := by decide +kernel

private theorem b29x106_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 106 ≤ i-j) (hD : i-j ≤ 119)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hj' : 118 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 118 by omega) (show j+1 ≤ 118 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15950 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16875 : radius s j ≤ 16875
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x106_facts lower51_29_ok b29x106_15950 (by decide +kernel) hii hi
      hr hx16875
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19200 : radius s j ≤ 19200
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x106_facts lower51_29_ok b29x106_16900 (by decide +kernel) hii hi
      (radius_next_step_End (r:=675) hx16875) hx19200
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x106_facts lower51_29_ok b29x106_19225 (by decide +kernel) hii hi
      (radius_next_step_End (r:=768) hx19200) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x120 : Policy := ⟨120,30,10400,151,1539,3876,2416⟩
private theorem b29x120_facts : Facts b29x120 := facts (by decide +kernel)
private theorem b29x120_16275 : Region b29x120 high579 29 16275 17125 137 := by decide +kernel
private theorem b29x120_17150 : Region b29x120 high579 29 17150 19625 137 := by decide +kernel
private theorem b29x120_19650 : Region b29x120 high579 29 19650 24275 137 := by decide +kernel

private theorem b29x120_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 120 ≤ i-j) (hD : i-j ≤ 137)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hj' : 131 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 131 by omega) (show j+1 ≤ 131 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16275 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17125 : radius s j ≤ 17125
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x120_facts high579_ok b29x120_16275 (by decide +kernel) hii hi
      hr hx17125
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19625 : radius s j ≤ 19625
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x120_facts high579_ok b29x120_17150 (by decide +kernel) hii hi
      (radius_next_step_End (r:=685) hx17125) hx19625
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x120_facts high579_ok b29x120_19650 (by decide +kernel) hii hi
      (radius_next_step_End (r:=785) hx19625) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x138 : Policy := ⟨138,30,10400,179,1539,4604,2864⟩
private theorem b29x138_facts : Facts b29x138 := facts (by decide +kernel)
private theorem b29x138_16675 : Region b29x138 lower65_30 29 16675 21300 148 := by decide +kernel
private theorem b29x138_21325 : Region b29x138 high639 29 21325 24275 148 := by decide +kernel

private theorem b29x138_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 138 ≤ i-j) (hD : i-j ≤ 148)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hj' : 147 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 147 by omega) (show j+1 ≤ 147 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16675 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx21300 : radius s j ≤ 21300
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x138_facts lower65_30_ok b29x138_16675 (by decide +kernel) hii hi
      hr hx21300
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x138_facts high639_ok b29x138_21325 (by decide +kernel) hii hi
      (radius_next_step_End (r:=852) hx21300) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b29x149 : Policy := ⟨149,30,10400,193,1539,4968,3088⟩
private theorem b29x149_facts : Facts b29x149 := facts (by decide +kernel)
private theorem b29x149_16950 : Region b29x149 high709 29 16950 17400 165 := by decide +kernel
private theorem b29x149_17425 : Region b29x149 high709 29 17425 19225 165 := by decide +kernel
private theorem b29x149_19250 : Region b29x149 high709 29 19250 24275 165 := by decide +kernel

private theorem b29x149_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 149 ≤ i-j) (hD : i-j ≤ 165)
    (_hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  have hj' : 158 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 158 by omega) (show j+1 ≤ 158 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16950 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17400 : radius s j ≤ 17400
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x149_facts high709_ok b29x149_16950 (by decide +kernel) hii hi
      hr hx17400
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19225 : radius s j ≤ 19225
  · exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x149_facts high709_ok b29x149_17425 (by decide +kernel) hii hi
      (radius_next_step_End (r:=696) hx17400) hx19225
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=29) (m0:=44) hp b29x149_facts high709_ok b29x149_19250 (by decide +kernel) hii hi
      (radius_next_step_End (r:=769) hx19225) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

theorem grid29 (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 50 ≤ i-j) (hD : i-j ≤ 165)
    (hm : 400*29+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 29 44) : False := by
  by_cases h55 : i-j ≤ 55
  · exact b29x50_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h66 : i-j ≤ 66
  · exact b29x56_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h77 : i-j ≤ 77
  · exact b29x67_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h88 : i-j ≤ 88
  · exact b29x78_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h94 : i-j ≤ 94
  · exact b29x89_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h96 : i-j ≤ 96
  · exact b29x95_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h98 : i-j ≤ 98
  · exact b29x97_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h105 : i-j ≤ 105
  · exact b29x99_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h119 : i-j ≤ 119
  · exact b29x106_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h137 : i-j ≤ 137
  · exact b29x120_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h148 : i-j ≤ 148
  · exact b29x138_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  exact b29x149_reject hp hs hS hj hJ (by omega) (by omega) hm hn


private def b30x50 : Policy := ⟨50,31,6400,48,2500,718,288⟩
private theorem b30x50_facts : Facts b30x50 := facts (by decide +kernel)
private theorem b30x50_15725 : Region b30x50 trial44_30_30 30 15725 17950 57 := by decide +kernel
private theorem b30x50_17975 : Region b30x50 trial44_30_30 30 17975 24275 57 := by decide +kernel

private theorem b30x50_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 50 ≤ i-j) (hD : i-j ≤ 57)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17950 : radius s j ≤ 17950
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x50_facts trial44_30_30_ok b30x50_15725 (by decide +kernel) hii hi
      hr hx17950
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x50_facts trial44_30_30_ok b30x50_17975 (by decide +kernel) hii hi
      (radius_next_step_End (r:=718) hx17950) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b30x58 : Policy := ⟨58,31,9200,39,1740,847,507⟩
private theorem b30x58_facts : Facts b30x58 := facts (by decide +kernel)
private theorem b30x58_15725 : Region b30x58 trial44_30_30 30 15725 17775 68 := by decide +kernel
private theorem b30x58_17800 : Region b30x58 trial44_30_30 30 17800 24275 68 := by decide +kernel

private theorem b30x58_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 58 ≤ i-j) (hD : i-j ≤ 68)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17775 : radius s j ≤ 17775
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x58_facts trial44_30_30_ok b30x58_15725 (by decide +kernel) hii hi
      hr hx17775
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x58_facts trial44_30_30_ok b30x58_17800 (by decide +kernel) hii hi
      (radius_next_step_End (r:=711) hx17775) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b30x69 : Policy := ⟨69,31,9200,68,1740,1514,884⟩
private theorem b30x69_facts : Facts b30x69 := facts (by decide +kernel)
private theorem b30x69_15725 : Region b30x69 trial44_30_30 30 15725 17975 79 := by decide +kernel
private theorem b30x69_18000 : Region b30x69 trial44_30_30 30 18000 24275 79 := by decide +kernel

private theorem b30x69_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 69 ≤ i-j) (hD : i-j ≤ 79)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17975 : radius s j ≤ 17975
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x69_facts trial44_30_30_ok b30x69_15725 (by decide +kernel) hii hi
      hr hx17975
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x69_facts trial44_30_30_ok b30x69_18000 (by decide +kernel) hii hi
      (radius_next_step_End (r:=719) hx17975) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b30x80 : Policy := ⟨80,31,9200,106,1740,2388,1378⟩
private theorem b30x80_facts : Facts b30x80 := facts (by decide +kernel)
private theorem b30x80_15725 : Region b30x80 trial44_30_30 30 15725 16750 90 := by decide +kernel
private theorem b30x80_16775 : Region b30x80 trial44_30_30 30 16775 19075 90 := by decide +kernel
private theorem b30x80_19100 : Region b30x80 trial44_30_30 30 19100 24275 90 := by decide +kernel

private theorem b30x80_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 80 ≤ i-j) (hD : i-j ≤ 90)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16750 : radius s j ≤ 16750
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x80_facts trial44_30_30_ok b30x80_15725 (by decide +kernel) hii hi
      hr hx16750
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19075 : radius s j ≤ 19075
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x80_facts trial44_30_30_ok b30x80_16775 (by decide +kernel) hii hi
      (radius_next_step_End (r:=670) hx16750) hx19075
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x80_facts trial44_30_30_ok b30x80_19100 (by decide +kernel) hii hi
      (radius_next_step_End (r:=763) hx19075) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b30x91 : Policy := ⟨91,31,9200,130,1740,2940,1690⟩
private theorem b30x91_facts : Facts b30x91 := facts (by decide +kernel)
private theorem b30x91_15725 : Region b30x91 trial44_30_30 30 15725 15875 95 := by decide +kernel
private theorem b30x91_15900 : Region b30x91 trial44_30_30 30 15900 16200 95 := by decide +kernel
private theorem b30x91_16225 : Region b30x91 trial44_30_30 30 16225 16825 95 := by decide +kernel
private theorem b30x91_16850 : Region b30x91 trial44_30_30 30 16850 18000 95 := by decide +kernel
private theorem b30x91_18025 : Region b30x91 trial44_30_30 30 18025 20275 95 := by decide +kernel
private theorem b30x91_20300 : Region b30x91 trial44_30_30 30 20300 24275 95 := by decide +kernel

private theorem b30x91_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 91 ≤ i-j) (hD : i-j ≤ 95)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx15875 : radius s j ≤ 15875
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x91_facts trial44_30_30_ok b30x91_15725 (by decide +kernel) hii hi
      hr hx15875
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16200 : radius s j ≤ 16200
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x91_facts trial44_30_30_ok b30x91_15900 (by decide +kernel) hii hi
      (radius_next_step_End (r:=635) hx15875) hx16200
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16825 : radius s j ≤ 16825
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x91_facts trial44_30_30_ok b30x91_16225 (by decide +kernel) hii hi
      (radius_next_step_End (r:=648) hx16200) hx16825
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18000 : radius s j ≤ 18000
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x91_facts trial44_30_30_ok b30x91_16850 (by decide +kernel) hii hi
      (radius_next_step_End (r:=673) hx16825) hx18000
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx20275 : radius s j ≤ 20275
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x91_facts trial44_30_30_ok b30x91_18025 (by decide +kernel) hii hi
      (radius_next_step_End (r:=720) hx18000) hx20275
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x91_facts trial44_30_30_ok b30x91_20300 (by decide +kernel) hii hi
      (radius_next_step_End (r:=811) hx20275) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b30x96 : Policy := ⟨96,31,9200,140,1740,3170,1820⟩
private theorem b30x96_facts : Facts b30x96 := facts (by decide +kernel)
private theorem b30x96_15775 : Region b30x96 brief47_31_24 30 15775 17100 101 := by decide +kernel
private theorem b30x96_17125 : Region b30x96 brief47_31_24 30 17125 20625 101 := by decide +kernel
private theorem b30x96_20650 : Region b30x96 brief47_31_24 30 20650 24275 101 := by decide +kernel

private theorem b30x96_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 96 ≤ i-j) (hD : i-j ≤ 101)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hj' : 111 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 111 by omega) (show j+1 ≤ 111 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15775 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17100 : radius s j ≤ 17100
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x96_facts brief47_31_24_ok b30x96_15775 (by decide +kernel) hii hi
      hr hx17100
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx20625 : radius s j ≤ 20625
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x96_facts brief47_31_24_ok b30x96_17125 (by decide +kernel) hii hi
      (radius_next_step_End (r:=684) hx17100) hx20625
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x96_facts brief47_31_24_ok b30x96_20650 (by decide +kernel) hii hi
      (radius_next_step_End (r:=825) hx20625) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b30x102 : Policy := ⟨102,31,9200,151,1740,3423,1963⟩
private theorem b30x102_facts : Facts b30x102 := facts (by decide +kernel)
private theorem b30x102_15900 : Region b30x102 lower49_30 30 15900 18125 109 := by decide +kernel
private theorem b30x102_18150 : Region b30x102 lower49_30 30 18150 24275 109 := by decide +kernel

private theorem b30x102_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 102 ≤ i-j) (hD : i-j ≤ 109)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hj' : 116 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 116 by omega) (show j+1 ≤ 116 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15900 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx18125 : radius s j ≤ 18125
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x102_facts lower49_30_ok b30x102_15900 (by decide +kernel) hii hi
      hr hx18125
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x102_facts lower49_30_ok b30x102_18150 (by decide +kernel) hii hi
      (radius_next_step_End (r:=725) hx18125) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b30x110 : Policy := ⟨110,31,9200,167,1740,3791,2171⟩
private theorem b30x110_facts : Facts b30x110 := facts (by decide +kernel)
private theorem b30x110_16075 : Region b30x110 high991 30 16075 17025 125 := by decide +kernel
private theorem b30x110_17050 : Region b30x110 high991 30 17050 19650 125 := by decide +kernel
private theorem b30x110_19675 : Region b30x110 high991 30 19675 24275 125 := by decide +kernel

private theorem b30x110_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 110 ≤ i-j) (hD : i-j ≤ 125)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hj' : 123 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 123 by omega) (show j+1 ≤ 123 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16075 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17025 : radius s j ≤ 17025
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x110_facts high991_ok b30x110_16075 (by decide +kernel) hii hi
      hr hx17025
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19650 : radius s j ≤ 19650
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x110_facts high991_ok b30x110_17050 (by decide +kernel) hii hi
      (radius_next_step_End (r:=681) hx17025) hx19650
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x110_facts high991_ok b30x110_19675 (by decide +kernel) hii hi
      (radius_next_step_End (r:=786) hx19650) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b30x126 : Policy := ⟨126,31,9200,193,1740,4389,2509⟩
private theorem b30x126_facts : Facts b30x126 := facts (by decide +kernel)
private theorem b30x126_16450 : Region b30x126 lower60_30 30 16450 21750 137 := by decide +kernel
private theorem b30x126_21775 : Region b30x126 lower60_30 30 21775 24275 137 := by decide +kernel

private theorem b30x126_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 126 ≤ i-j) (hD : i-j ≤ 137)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hj' : 138 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 138 by omega) (show j+1 ≤ 138 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16450 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx21750 : radius s j ≤ 21750
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x126_facts lower60_30_ok b30x126_16450 (by decide +kernel) hii hi
      hr hx21750
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x126_facts lower60_30_ok b30x126_21775 (by decide +kernel) hii hi
      (radius_next_step_End (r:=870) hx21750) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b30x138 : Policy := ⟨138,31,9200,193,1740,4389,2509⟩
private theorem b30x138_facts : Facts b30x138 := facts (by decide +kernel)
private theorem b30x138_16725 : Region b30x138 lower65_30 30 16725 17450 155 := by decide +kernel
private theorem b30x138_17475 : Region b30x138 lower65_30 30 17475 19550 155 := by decide +kernel
private theorem b30x138_19575 : Region b30x138 lower65_30 30 19575 24275 155 := by decide +kernel

private theorem b30x138_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 138 ≤ i-j) (hD : i-j ≤ 155)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hj' : 149 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 149 by omega) (show j+1 ≤ 149 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17450 : radius s j ≤ 17450
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x138_facts lower65_30_ok b30x138_16725 (by decide +kernel) hii hi
      hr hx17450
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19550 : radius s j ≤ 19550
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x138_facts lower65_30_ok b30x138_17475 (by decide +kernel) hii hi
      (radius_next_step_End (r:=698) hx17450) hx19550
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x138_facts lower65_30_ok b30x138_19575 (by decide +kernel) hii hi
      (radius_next_step_End (r:=782) hx19550) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b30x156 : Policy := ⟨156,31,9200,193,1740,4389,2509⟩
private theorem b30x156_facts : Facts b30x156 := facts (by decide +kernel)
private theorem b30x156_17125 : Region b30x156 high733 30 17125 17150 165 := by decide +kernel
private theorem b30x156_17175 : Region b30x156 high733 30 17175 17325 165 := by decide +kernel
private theorem b30x156_17350 : Region b30x156 high733 30 17350 17850 165 := by decide +kernel
private theorem b30x156_17875 : Region b30x156 high733 30 17875 19525 165 := by decide +kernel
private theorem b30x156_19550 : Region b30x156 high733 30 19550 24275 165 := by decide +kernel

private theorem b30x156_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 156 ≤ i-j) (hD : i-j ≤ 165)
    (_hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  have hj' : 165 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 165 by omega) (show j+1 ≤ 165 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 17125 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17150 : radius s j ≤ 17150
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x156_facts high733_ok b30x156_17125 (by decide +kernel) hii hi
      hr hx17150
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx17325 : radius s j ≤ 17325
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x156_facts high733_ok b30x156_17175 (by decide +kernel) hii hi
      (radius_next_step_End (r:=686) hx17150) hx17325
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx17850 : radius s j ≤ 17850
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x156_facts high733_ok b30x156_17350 (by decide +kernel) hii hi
      (radius_next_step_End (r:=693) hx17325) hx17850
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19525 : radius s j ≤ 19525
  · exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x156_facts high733_ok b30x156_17875 (by decide +kernel) hii hi
      (radius_next_step_End (r:=714) hx17850) hx19525
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=30) (m0:=44) hp b30x156_facts high733_ok b30x156_19550 (by decide +kernel) hii hi
      (radius_next_step_End (r:=781) hx19525) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

theorem grid30 (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 50 ≤ i-j) (hD : i-j ≤ 165)
    (hm : 400*30+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 30 44) : False := by
  by_cases h57 : i-j ≤ 57
  · exact b30x50_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h68 : i-j ≤ 68
  · exact b30x58_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h79 : i-j ≤ 79
  · exact b30x69_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h90 : i-j ≤ 90
  · exact b30x80_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h95 : i-j ≤ 95
  · exact b30x91_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h101 : i-j ≤ 101
  · exact b30x96_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h109 : i-j ≤ 109
  · exact b30x102_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h125 : i-j ≤ 125
  · exact b30x110_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h137 : i-j ≤ 137
  · exact b30x126_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h155 : i-j ≤ 155
  · exact b30x138_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  exact b30x156_reject hp hs hS hj hJ (by omega) (by omega) hm hn


open FineGate.Force.Curved.CutBills

/-- Exclusion on the actual real-valued candidate, prior to any price rounding.
The two estimates on jump and displacement are explicit inputs. -/
theorem exclude_next44 {T : ℝ → ℝ} {t x q U : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t x)
    (ho : Reach T (R (p.fit T)) x q)
    (hc : Candidate T (R (p.fit T)) x q U) (ha : x ∈ Ico (13:ℝ) 20)
    (hr : R (p.fit T) U ∈ Ico (0.29:ℝ) 0.31)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hu : q < goal x (R (p.fit T) x))
    (hg : 4.4 ≤ U-leftSignal T (x+q)) (hD : 1.25 ≤ U-(x+q)) : False := by
  have hq' : 1.2 < q := by linarith only [hq.1]
  let s := ⌊4*(x-10)⌋₊
  have hs : 12 ≤ s := by
    apply Nat.le_floor
    norm_num
    linarith only [ha.1]
  have he : x ∈ Icc (centerLo s) (centerHi s) := by
    have h := Nat.floor_le (show 0 ≤ 4*(x-10) by linarith only [ha.1])
    have h' := Nat.lt_floor_add_one (4*(x-10))
    unfold centerHi centerLo s
    constructor <;> linarith only [h,h']
  have hS : s < 40 := by
    have h := he.1
    unfold centerLo at h
    exact_mod_cast (show (s:ℝ) < 40 by linarith only [h,ha.2])
  have h₄ : s < 40 ↔ x < 20 := iff_of_true hS ha.2
  have h₆ : s < 60 ↔ x < 25 := iff_of_true (by omega) (by linarith only [ha.2])
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq' hu
  obtain ⟨m,M,β,ξ,c,hc'⟩ := band_select hi he.2
  have hrow := row_code hc' h₄ h₆
  have hn := necessary ht hp hk hi ho (by omega : s < 124) he hc' h₆
    (Rows40.marks hi (by linarith only [ha.1])) hq' hu hc hh (next:=false) (by simp)
  have hv := hh.vCell
  unfold floorV at hv
  have hkl : 29 ≤ k := by
    have h : (28:ℝ) < k := by linarith only [hr.1,hv.2]
    have h' : 28 < k := by exact_mod_cast h
    omega
  have hku : k < 31 := by
    exact_mod_cast (show (k:ℝ) < 31 by linarith only [hr.2,hv.1])
  obtain ⟨_,hJ,hd,hU,_⟩ := early_limits hp hrow hS (by omega) hn
  have hj : 109 ≤ j := by
    have h := hh.qCell.2
    unfold node at h
    have h' : 108 < j := by exact_mod_cast (show (108:ℝ) < j by linarith only [h,hq.1])
    omega
  have hd' : 50 ≤ i-j := by
    have h := hh.dCell.2
    unfold floorD node at h
    have h' : j + 49 < i := by
      exact_mod_cast (show (j:ℝ)+49 < i by linarith only [h,hD])
    omega
  have hm := (Rows60.exact_price hn.gate (by omega)).1
  have hb := bills (m0:=44) ht hp hk hi ho hc he hh (by omega) (by norm_num; linarith only [hg])
  rcases show k=29 ∨ k=30 by omega with h|h
  · subst k
    exact grid29 hp hs hS hj hJ hd' (by omega) hm hb
  subst k
  exact grid30 hp hs hS hj hJ hd' (by omega) hm hb


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLower
end

/- Shelf -/
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial44_31_30
private theorem trial0 : blockTotal (blockTerm 44 93454679184974266368 655) 131 = 2556135224338731470782946067114 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 44 93454679184974266368 655) (131+x)) 131 = 40301432082500494722770048564219 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 44 93454679184974266368 655) (262+x)) 131 = 414839646782702755493764552787592 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 44 93454679184974266368 655) (393+x)) 131 = 2469799130910404269727548206580477 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 44 93454679184974266368 655) (524+x)) 131 = 3527498414632097293530332439247629 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 44 1314330515251805952 30 701 (fun _ => (655,93454679184974266368))) (0+x)) 100 = 88881899510810167796854365502242453834415046649111332103467 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 44 1314330515251805952 30 701 (fun _ => (655,93454679184974266368))) (0+x)) (100+x)) 100 = 1215290361134676241651135935363963505080959700021324870304927 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 44 1314330515251805952 30 701 (fun _ => (655,93454679184974266368))) (0+x)) (200+x)) 100 = 13270666092155520067075295367319314358975355206573351144366376 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 44 1314330515251805952 30 701 (fun _ => (655,93454679184974266368))) (0+x)) (300+x)) 100 = 117371345460610204533836777340797738716624239590104870610903661 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 44 1314330515251805952 30 701 (fun _ => (655,93454679184974266368))) (0+x)) (400+x)) 100 = 864692259860892052860425708825090669049278276358183834858963882 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 44 1314330515251805952 30 701 (fun _ => (655,93454679184974266368))) (500+x)) 100 = 5688065735983359820410981030495537027223770376914733470367872357 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 44 1314330515251805952 30 701 (fun _ => (655,93454679184974266368))) (500+x)) (100+x)) 100 = 45077278160684636189478606579059896561690273888710055023754377619 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 44 1314330515251805952 30 701 (fun _ => (655,93454679184974266368))) (500+x)) (200+x)) 100 = 57560428579261123677540048196927871194059300013737619061686293795 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 44 1314330515251805952 30 701 (fun _ => (655,93454679184974266368))) (500+x)) (300+x)) 100 = 10920218404774724817256328601010086575362782105269335810886832586 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 44 1314330515251805952 30 701 (fun _ => (655,93454679184974266368))) (500+x)) (400+x)) 100 = 1589792320308563937027278475156013805334235828307553064370180108 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 44 1314330515251805952 30 701 (fun _ => (655,93454679184974266368))) (1000+x)) 100 = 183088111705077714870478478210877088518714211346846942008463911 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 44 1314330515251805952 30 701 (fun _ => (655,93454679184974266368))) (1000+x)) (100+x)) 100 = 16559206862146282300679379969937530745341058431837643363102688 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 44 1314330515251805952 30 701 (fun _ => (655,93454679184974266368))) (1000+x)) (200+x)) 100 = 1171368258470006418406644082676425307609174259341713669881534 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 44 1314330515251805952 30 701 (fun _ => (655,93454679184974266368))) (1000+x)) (300+x)) 100 = 64770252764437757696606588634161958946243326502292121638257 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 44 1314330515251805952 30 701 (fun _ => (655,93454679184974266368))) (1000+x)) (400+x)) 100 = 2798829142048365365356373025512199676233495698512131614945 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 44 1314330515251805952 30 701 (fun _ => (655,93454679184974266368))) (1500+x)) 100 = 94494488726382869110223395272089443445905222145184834335 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 44 1314330515251805952 30 701 (fun _ => (655,93454679184974266368))) (1500+x)) (100+x)) 100 = 2492189811387796734119749878305517055513527325619076904 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 44 1314330515251805952 30 701 (fun _ => (655,93454679184974266368))) (1500+x)) (200+x)) 100 = 51335610104582569617074260064758466514259390152016160 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 44 1314330515251805952 30 701 (fun _ => (655,93454679184974266368))) (1500+x)) (300+x)) 100 = 825735947362771340066091898118235063471140599875519 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 44 1314330515251805952 30 701 (fun _ => (655,93454679184974266368))) (1500+x)) (400+x)) 100 = 10369890412853190910507645214223155230730968582196 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial44_31_30
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial70_31_18
private theorem trial0 : blockTotal (blockTerm 70 157981289350677692416 545) 109 = 3785750117167119074550247036518 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 70 157981289350677692416 545) (109+x)) 109 = 40694831054068411653685189261523 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 70 157981289350677692416 545) (218+x)) 109 = 326679524552840592342966855695233 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 70 157981289350677692416 545) (327+x)) 109 = 1904126059008789542012896042284270 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 70 157981289350677692416 545) (436+x)) 109 = 4147573181539271089390467984544348 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 70 1660206966633860352 18 574 (fun _ => (545,157981289350677692416))) (0+x)) 100 = 205777591399832149126620988107684620918330174773112021322622 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 70 1660206966633860352 18 574 (fun _ => (545,157981289350677692416))) (0+x)) (100+x)) 100 = 2624872538047507975792163796609450846420462858598866427551530 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 70 1660206966633860352 18 574 (fun _ => (545,157981289350677692416))) (0+x)) (200+x)) 100 = 27602791953297515483877773852554161050267308879590230776555004 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 70 1660206966633860352 18 574 (fun _ => (545,157981289350677692416))) (0+x)) (300+x)) 100 = 249913570288885995246552290561207149572367735192175053960033506 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 70 1660206966633860352 18 574 (fun _ => (545,157981289350677692416))) (0+x)) (400+x)) 100 = 2219055085289790220142667153934711940161925180787200776909081639 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 70 1660206966633860352 18 574 (fun _ => (545,157981289350677692416))) (500+x)) 100 = 26974399263595936627667591992996223183675428479918434461590306994 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 70 1660206966633860352 18 574 (fun _ => (545,157981289350677692416))) (500+x)) (100+x)) 100 = 10520821388609055913586923881472769955264359235230545014283133862 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 70 1660206966633860352 18 574 (fun _ => (545,157981289350677692416))) (500+x)) (200+x)) 100 = 681840822763793688712685026464262272519565659624747404238144933 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 70 1660206966633860352 18 574 (fun _ => (545,157981289350677692416))) (500+x)) (300+x)) 100 = 35602895760538369313313655289597157418024099671994441865544474 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 70 1660206966633860352 18 574 (fun _ => (545,157981289350677692416))) (500+x)) (400+x)) 100 = 1460376770658882994299780175454782262939216478250090814717264 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 70 1660206966633860352 18 574 (fun _ => (545,157981289350677692416))) (1000+x)) 100 = 46843003285510519897152978887855891242025971417481353402549 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 70 1660206966633860352 18 574 (fun _ => (545,157981289350677692416))) (1000+x)) (100+x)) 100 = 1175867001039884046261865446696771192179636851639365805621 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 70 1660206966633860352 18 574 (fun _ => (545,157981289350677692416))) (1000+x)) (200+x)) 100 = 23052546766518820115055434830194460623608267967654338493 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 70 1660206966633860352 18 574 (fun _ => (545,157981289350677692416))) (1000+x)) (300+x)) 100 = 352898082863234217751032534883279460862294244679807430 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 70 1660206966633860352 18 574 (fun _ => (545,157981289350677692416))) (1000+x)) (400+x)) 100 = 4217701191756632830417936107712033897480926533023765 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 70 1660206966633860352 18 574 (fun _ => (545,157981289350677692416))) (1500+x)) 100 = 39348573944501524362777605206224962378398334007721 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 70 1660206966633860352 18 574 (fun _ => (545,157981289350677692416))) (1500+x)) (100+x)) 100 = 286513871127817163328569059000232385067678008514 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 70 1660206966633860352 18 574 (fun _ => (545,157981289350677692416))) (1500+x)) (200+x)) 100 = 1628294496343725996645867581476811152923655291 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 70 1660206966633860352 18 574 (fun _ => (545,157981289350677692416))) (1500+x)) (300+x)) 100 = 7257740926941325036884192410952645129070538 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 70 1660206966633860352 18 574 (fun _ => (545,157981289350677692416))) (1500+x)) (400+x)) 100 = 29348590710496821521210498687059986183327 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsLowerOrders.trial70_31_18
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLowerPack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries_Shelf {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def trial44_31_30 : Quote := ⟨44,31,30,1314330515251805952,281393108902077817,701,354,71,93454679184974266368⟩
theorem trial44_31_30_ok : Good trial44_31_30 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Shelf (q:=trial44_31_30) (h:=655) (by decide +kernel) Acc.RowsLowerOrders.trial44_31_30.trialOK_here Acc.RowsLowerOrders.trial44_31_30.pricing⟩

def trial70_31_18 : Quote := ⟨70,31,18,1660206966633860352,93881187293013236,574,375,49,157981289350677692416⟩
theorem trial70_31_18_ok : Good trial70_31_18 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Shelf (q:=trial70_31_18) (h:=545) (by decide +kernel) Acc.RowsLowerOrders.trial70_31_18.trialOK_here Acc.RowsLowerOrders.trial70_31_18.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLowerPack
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLower
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Rows60Rapid Rows60Pack Rows40Pack Rows34Pack RowsLowerPack
set_option maxHeartbeats 65000000
set_option maxRecDepth 60000
set_option Elab.async false
variable {p : Parameters} {s i j : ℕ}

private theorem radius_next_step_Shelf {r s j : ℕ} (h : ¬radius s j ≤ 25*r) :
    25*(r+1) ≤ radius s j := by
  unfold radius at h ⊢
  omega



private def b31x50 : Policy := ⟨50,32,5000,104,3200,1250,260⟩
private theorem b31x50_facts : Facts b31x50 := facts (by decide +kernel)
private theorem b31x50_15725 : Region b31x50 trial44_31_30 31 15725 17825 57 := by decide +kernel
private theorem b31x50_17850 : Region b31x50 trial44_31_30 31 17850 24275 57 := by decide +kernel

private theorem b31x50_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 50 ≤ i-j) (hD : i-j ≤ 57)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17825 : radius s j ≤ 17825
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x50_facts trial44_31_30_ok b31x50_15725 (by decide +kernel) hii hi
      hr hx17825
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x50_facts trial44_31_30_ok b31x50_17850 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=713) hx17825) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x58 : Policy := ⟨58,32,5600,193,2858,2652,772⟩
private theorem b31x58_facts : Facts b31x58 := facts (by decide +kernel)
private theorem b31x58_15725 : Region b31x58 trial44_31_30 31 15725 17775 69 := by decide +kernel
private theorem b31x58_17800 : Region b31x58 trial44_31_30 31 17800 24275 69 := by decide +kernel

private theorem b31x58_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 58 ≤ i-j) (hD : i-j ≤ 69)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17775 : radius s j ≤ 17775
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x58_facts trial44_31_30_ok b31x58_15725 (by decide +kernel) hii hi
      hr hx17775
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x58_facts trial44_31_30_ok b31x58_17800 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=711) hx17775) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x70 : Policy := ⟨70,32,7000,150,2286,2575,1125⟩
private theorem b31x70_facts : Facts b31x70 := facts (by decide +kernel)
private theorem b31x70_15725 : Region b31x70 trial44_31_30 31 15725 16725 83 := by decide +kernel
private theorem b31x70_16750 : Region b31x70 trial44_31_30 31 16750 19400 83 := by decide +kernel
private theorem b31x70_19425 : Region b31x70 trial44_31_30 31 19425 24275 83 := by decide +kernel

private theorem b31x70_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 70 ≤ i-j) (hD : i-j ≤ 83)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16725 : radius s j ≤ 16725
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x70_facts trial44_31_30_ok b31x70_15725 (by decide +kernel) hii hi
      hr hx16725
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19400 : radius s j ≤ 19400
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x70_facts trial44_31_30_ok b31x70_16750 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=669) hx16725) hx19400
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x70_facts trial44_31_30_ok b31x70_19425 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=776) hx19400) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x84 : Policy := ⟨84,32,7950,152,2013,2971,1501⟩
private theorem b31x84_facts : Facts b31x84 := facts (by decide +kernel)
private theorem b31x84_15725 : Region b31x84 trial44_31_30 31 15725 16025 92 := by decide +kernel
private theorem b31x84_16050 : Region b31x84 trial44_31_30 31 16050 16700 92 := by decide +kernel
private theorem b31x84_16725 : Region b31x84 trial44_31_30 31 16725 18150 92 := by decide +kernel
private theorem b31x84_18175 : Region b31x84 trial44_31_30 31 18175 21375 92 := by decide +kernel
private theorem b31x84_21400 : Region b31x84 trial44_31_30 31 21400 24275 92 := by decide +kernel

private theorem b31x84_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 84 ≤ i-j) (hD : i-j ≤ 92)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16025 : radius s j ≤ 16025
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x84_facts trial44_31_30_ok b31x84_15725 (by decide +kernel) hii hi
      hr hx16025
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16700 : radius s j ≤ 16700
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x84_facts trial44_31_30_ok b31x84_16050 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=641) hx16025) hx16700
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18150 : radius s j ≤ 18150
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x84_facts trial44_31_30_ok b31x84_16725 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=668) hx16700) hx18150
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx21375 : radius s j ≤ 21375
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x84_facts trial44_31_30_ok b31x84_18175 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=726) hx18150) hx21375
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x84_facts trial44_31_30_ok b31x84_21400 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=855) hx21375) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x93 : Policy := ⟨93,32,8000,175,2000,3450,1750⟩
private theorem b31x93_facts : Facts b31x93 := facts (by decide +kernel)
private theorem b31x93_15750 : Region b31x93 brief46_34_36 31 15750 16875 94 := by decide +kernel
private theorem b31x93_16900 : Region b31x93 brief46_32_21 31 16900 19025 94 := by decide +kernel
private theorem b31x93_19050 : Region b31x93 brief46_32_21 31 19050 24275 94 := by decide +kernel

private theorem b31x93_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 93 ≤ i-j) (hD : i-j ≤ 94)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hj' : 110 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15750 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16875 : radius s j ≤ 16875
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x93_facts brief46_34_36_ok b31x93_15750 (by decide +kernel) hii hi
      hr hx16875
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19025 : radius s j ≤ 19025
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x93_facts brief46_32_21_ok b31x93_16900 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=675) hx16875) hx19025
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x93_facts brief46_32_21_ok b31x93_19050 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=761) hx19025) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x95 : Policy := ⟨95,32,8000,180,2000,3550,1800⟩
private theorem b31x95_facts : Facts b31x95 := facts (by decide +kernel)
private theorem b31x95_15800 : Region b31x95 brief47_31_24 31 15800 18800 97 := by decide +kernel
private theorem b31x95_18825 : Region b31x95 brief47_31_24 31 18825 24275 97 := by decide +kernel

private theorem b31x95_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 95 ≤ i-j) (hD : i-j ≤ 97)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hj' : 112 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 112 by omega) (show j+1 ≤ 112 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15800 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx18800 : radius s j ≤ 18800
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x95_facts brief47_31_24_ok b31x95_15800 (by decide +kernel) hii hi
      hr hx18800
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x95_facts brief47_31_24_ok b31x95_18825 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=752) hx18800) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x98 : Policy := ⟨98,32,8000,187,2000,3690,1870⟩
private theorem b31x98_facts : Facts b31x98 := facts (by decide +kernel)
private theorem b31x98_15850 : Region b31x98 lower48_31 31 15850 16975 106 := by decide +kernel
private theorem b31x98_17000 : Region b31x98 lower48_31 31 17000 19850 106 := by decide +kernel
private theorem b31x98_19875 : Region b31x98 lower48_31 31 19875 24275 106 := by decide +kernel

private theorem b31x98_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 98 ≤ i-j) (hD : i-j ≤ 106)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hj' : 114 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 114 by omega) (show j+1 ≤ 114 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15850 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16975 : radius s j ≤ 16975
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x98_facts lower48_31_ok b31x98_15850 (by decide +kernel) hii hi
      hr hx16975
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19850 : radius s j ≤ 19850
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x98_facts lower48_31_ok b31x98_17000 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=679) hx16975) hx19850
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x98_facts lower48_31_ok b31x98_19875 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=794) hx19850) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x107 : Policy := ⟨107,32,8000,193,2000,3810,1930⟩
private theorem b31x107_facts : Facts b31x107 := facts (by decide +kernel)
private theorem b31x107_16050 : Region b31x107 lower52_33 31 16050 18600 113 := by decide +kernel
private theorem b31x107_18625 : Region b31x107 lower52_33 31 18625 24275 113 := by decide +kernel

private theorem b31x107_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 107 ≤ i-j) (hD : i-j ≤ 113)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hj' : 122 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 122 by omega) (show j+1 ≤ 122 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16050 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx18600 : radius s j ≤ 18600
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x107_facts lower52_33_ok b31x107_16050 (by decide +kernel) hii hi
      hr hx18600
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x107_facts lower52_33_ok b31x107_18625 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=744) hx18600) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x114 : Policy := ⟨114,32,8000,193,2000,3810,1930⟩
private theorem b31x114_facts : Facts b31x114 := facts (by decide +kernel)
private theorem b31x114_16200 : Region b31x114 high556 31 16200 17025 122 := by decide +kernel
private theorem b31x114_17050 : Region b31x114 high556 31 17050 19175 122 := by decide +kernel
private theorem b31x114_19200 : Region b31x114 high556 31 19200 24275 122 := by decide +kernel

private theorem b31x114_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 114 ≤ i-j) (hD : i-j ≤ 122)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hj' : 128 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 128 by omega) (show j+1 ≤ 128 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16200 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17025 : radius s j ≤ 17025
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x114_facts high556_ok b31x114_16200 (by decide +kernel) hii hi
      hr hx17025
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19175 : radius s j ≤ 19175
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x114_facts high556_ok b31x114_17050 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=681) hx17025) hx19175
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x114_facts high556_ok b31x114_19200 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=767) hx19175) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x123 : Policy := ⟨123,32,8000,193,2000,3810,1930⟩
private theorem b31x123_facts : Facts b31x123 := facts (by decide +kernel)
private theorem b31x123_16400 : Region b31x123 high596 31 16400 16425 134 := by decide +kernel
private theorem b31x123_16450 : Region b31x123 high596 31 16450 16550 134 := by decide +kernel
private theorem b31x123_16575 : Region b31x123 high596 31 16575 16925 134 := by decide +kernel
private theorem b31x123_16950 : Region b31x123 high596 31 16950 17950 134 := by decide +kernel
private theorem b31x123_17975 : Region b31x123 high596 31 17975 21100 134 := by decide +kernel
private theorem b31x123_21125 : Region b31x123 high596 31 21125 24275 134 := by decide +kernel

private theorem b31x123_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 123 ≤ i-j) (hD : i-j ≤ 134)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hj' : 136 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 136 by omega) (show j+1 ≤ 136 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16400 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16425 : radius s j ≤ 16425
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x123_facts high596_ok b31x123_16400 (by decide +kernel) hii hi
      hr hx16425
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16550 : radius s j ≤ 16550
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x123_facts high596_ok b31x123_16450 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=657) hx16425) hx16550
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx16925 : radius s j ≤ 16925
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x123_facts high596_ok b31x123_16575 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=662) hx16550) hx16925
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx17950 : radius s j ≤ 17950
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x123_facts high596_ok b31x123_16950 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=677) hx16925) hx17950
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx21100 : radius s j ≤ 21100
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x123_facts high596_ok b31x123_17975 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=718) hx17950) hx21100
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x123_facts high596_ok b31x123_21125 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=844) hx21100) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x135 : Policy := ⟨135,32,8000,193,2000,3810,1930⟩
private theorem b31x135_facts : Facts b31x135 := facts (by decide +kernel)
private theorem b31x135_16675 : Region b31x135 high646 31 16675 17075 145 := by decide +kernel
private theorem b31x135_17100 : Region b31x135 high646 31 17100 18400 145 := by decide +kernel
private theorem b31x135_18425 : Region b31x135 high646 31 18425 23100 145 := by decide +kernel
private theorem b31x135_23125 : Region b31x135 high646 31 23125 24275 145 := by decide +kernel

private theorem b31x135_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 135 ≤ i-j) (hD : i-j ≤ 145)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hj' : 147 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 147 by omega) (show j+1 ≤ 147 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16675 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17075 : radius s j ≤ 17075
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x135_facts high646_ok b31x135_16675 (by decide +kernel) hii hi
      hr hx17075
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18400 : radius s j ≤ 18400
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x135_facts high646_ok b31x135_17100 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=683) hx17075) hx18400
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx23100 : radius s j ≤ 23100
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x135_facts high646_ok b31x135_18425 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=736) hx18400) hx23100
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x135_facts high646_ok b31x135_23125 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=924) hx23100) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x146 : Policy := ⟨146,32,8000,193,2000,3810,1930⟩
private theorem b31x146_facts : Facts b31x146 := facts (by decide +kernel)
private theorem b31x146_16925 : Region b31x146 high646 31 16925 16950 147 := by decide +kernel
private theorem b31x146_16975 : Region b31x146 high646 31 16975 17100 147 := by decide +kernel
private theorem b31x146_17125 : Region b31x146 high646 31 17125 17525 147 := by decide +kernel
private theorem b31x146_17550 : Region b31x146 high646 31 17550 18850 147 := by decide +kernel
private theorem b31x146_18875 : Region b31x146 high646 31 18875 23450 147 := by decide +kernel
private theorem b31x146_23475 : Region b31x146 high646 31 23475 24275 147 := by decide +kernel

private theorem b31x146_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 146 ≤ i-j) (hD : i-j ≤ 147)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hj' : 157 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 157 by omega) (show j+1 ≤ 157 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16925 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx16950 : radius s j ≤ 16950
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x146_facts high646_ok b31x146_16925 (by decide +kernel) hii hi
      hr hx16950
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx17100 : radius s j ≤ 17100
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x146_facts high646_ok b31x146_16975 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=678) hx16950) hx17100
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx17525 : radius s j ≤ 17525
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x146_facts high646_ok b31x146_17125 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=684) hx17100) hx17525
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx18850 : radius s j ≤ 18850
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x146_facts high646_ok b31x146_17550 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=701) hx17525) hx18850
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx23450 : radius s j ≤ 23450
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x146_facts high646_ok b31x146_18875 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=754) hx18850) hx23450
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x146_facts high646_ok b31x146_23475 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=938) hx23450) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x148 : Policy := ⟨148,32,8000,193,2000,3810,1930⟩
private theorem b31x148_facts : Facts b31x148 := facts (by decide +kernel)
private theorem b31x148_16975 : Region b31x148 trial70_31_18 31 16975 24275 151 := by decide +kernel

private theorem b31x148_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 148 ≤ i-j) (hD : i-j ≤ 151)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hj' : 159 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 159 by omega) (show j+1 ≤ 159 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 16975 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x148_facts trial70_31_18_ok b31x148_16975 (by decide +kernel) hii hi
      hr hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

private def b31x152 : Policy := ⟨152,32,8000,193,2000,3810,1930⟩
private theorem b31x152_facts : Facts b31x152 := facts (by decide +kernel)
private theorem b31x152_17075 : Region b31x152 trial70_31_18 31 17075 17250 165 := by decide +kernel
private theorem b31x152_17275 : Region b31x152 trial70_31_18 31 17275 17850 165 := by decide +kernel
private theorem b31x152_17875 : Region b31x152 trial70_31_18 31 17875 19700 165 := by decide +kernel
private theorem b31x152_19725 : Region b31x152 trial70_31_18 31 19725 24275 165 := by decide +kernel

private theorem b31x152_reject (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 152 ≤ i-j) (hD : i-j ≤ 165)
    (_hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  have hj' : 163 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 163 by omega) (show j+1 ≤ 163 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 17075 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 24275 := by unfold radius;omega
  by_cases hx17250 : radius s j ≤ 17250
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x152_facts trial70_31_18_ok b31x152_17075 (by decide +kernel) hii hi
      hr hx17250
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx17850 : radius s j ≤ 17850
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x152_facts trial70_31_18_ok b31x152_17275 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=690) hx17250) hx17850
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  by_cases hx19700 : radius s j ≤ 19700
  · exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x152_facts trial70_31_18_ok b31x152_17875 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=714) hx17850) hx19700
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn
  exact reject (s:=s) (i:=i) (j:=j) (k:=31) (m0:=44) hp b31x152_facts trial70_31_18_ok b31x152_19725 (by decide +kernel) hii hi
      (radius_next_step_Shelf (r:=788) hx19700) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel) hn

theorem grid31 (hp : p.σ=5) (hs : 12 ≤ s) (hS : s < 40)
    (hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 50 ≤ i-j) (hD : i-j ≤ 165)
    (hm : 400*31+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Bills p s i j 31 44) : False := by
  by_cases h57 : i-j ≤ 57
  · exact b31x50_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h69 : i-j ≤ 69
  · exact b31x58_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h83 : i-j ≤ 83
  · exact b31x70_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h92 : i-j ≤ 92
  · exact b31x84_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h94 : i-j ≤ 94
  · exact b31x93_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h97 : i-j ≤ 97
  · exact b31x95_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h106 : i-j ≤ 106
  · exact b31x98_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h113 : i-j ≤ 113
  · exact b31x107_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h122 : i-j ≤ 122
  · exact b31x114_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h134 : i-j ≤ 134
  · exact b31x123_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h145 : i-j ≤ 145
  · exact b31x135_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h147 : i-j ≤ 147
  · exact b31x146_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h151 : i-j ≤ 151
  · exact b31x148_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  exact b31x152_reject hp hs hS hj hJ (by omega) (by omega) hm hn

open FineGate.Force.Curved.CutBills

/-- Exclusion on the actual real-valued candidate, prior to any price rounding.
The two estimates on jump and displacement are explicit inputs. -/
theorem exclude_top44 {T : ℝ → ℝ} {t x q U : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t x)
    (ho : Reach T (R (p.fit T)) x q)
    (hc : Candidate T (R (p.fit T)) x q U) (ha : x ∈ Ico (13:ℝ) 20)
    (hr : R (p.fit T) U ∈ Ico (0.31:ℝ) 0.32)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hu : q < goal x (R (p.fit T) x))
    (hg : 4.4 ≤ U-leftSignal T (x+q)) (hD : 1.25 ≤ U-(x+q)) : False := by
  have hq' : 1.2 < q := by linarith only [hq.1]
  let s := ⌊4*(x-10)⌋₊
  have hs : 12 ≤ s := by
    apply Nat.le_floor
    norm_num
    linarith only [ha.1]
  have he : x ∈ Icc (centerLo s) (centerHi s) := by
    have h := Nat.floor_le (show 0 ≤ 4*(x-10) by linarith only [ha.1])
    have h' := Nat.lt_floor_add_one (4*(x-10))
    unfold centerHi centerLo s
    constructor <;> linarith only [h,h']
  have hS : s < 40 := by
    have h := he.1
    unfold centerLo at h
    exact_mod_cast (show (s:ℝ) < 40 by linarith only [h,ha.2])
  have h₄ : s < 40 ↔ x < 20 := iff_of_true hS ha.2
  have h₆ : s < 60 ↔ x < 25 := iff_of_true (by omega) (by linarith only [ha.2])
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq' hu
  obtain ⟨m,M,β,ξ,c,hc'⟩ := band_select hi he.2
  have hrow := row_code hc' h₄ h₆
  have hn := necessary ht hp hk hi ho (by omega : s < 124) he hc' h₆
    (Rows40.marks hi (by linarith only [ha.1])) hq' hu hc hh (next:=false) (by simp)
  have hv := hh.vCell
  unfold floorV at hv
  have hkl : 31 ≤ k := by
    have h : (30:ℝ) < k := by linarith only [hr.1,hv.2]
    have h' : 30 < k := by exact_mod_cast h
    omega
  have hku : k < 32 := by
    exact_mod_cast (show (k:ℝ) < 32 by linarith only [hr.2,hv.1])
  obtain ⟨_,hJ,hd,hU,_⟩ := early_limits hp hrow hS (by omega) hn
  have hj : 109 ≤ j := by
    have h := hh.qCell.2
    unfold node at h
    have h' : 108 < j := by exact_mod_cast (show (108:ℝ) < j by linarith only [h,hq.1])
    omega
  have hd' : 50 ≤ i-j := by
    have h := hh.dCell.2
    unfold floorD node at h
    have h' : j + 49 < i := by
      exact_mod_cast (show (j:ℝ)+49 < i by linarith only [h,hD])
    omega
  have hm := (Rows60.exact_price hn.gate (by omega)).1
  have hb := bills (m0:=44) ht hp hk hi ho hc he hh (by omega) (by norm_num; linarith only [hg])
  have heq : k=31 := by omega
  subst k
  exact grid31 hp hs hS hj hJ hd' (by omega) hm hb

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLower
end

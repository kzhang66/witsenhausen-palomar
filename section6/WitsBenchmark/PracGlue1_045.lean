/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_044_F_M
public import WitsBenchmark.PracSlice1_046_F_M
public import WitsBenchmark.PracSlice1_048_F_M

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_045 :
    Segment basis1 37440 entry1_045 41600 cut1_0650
      27700915588521106924583786846338587128090126415355418582
      641051589011322620848936655171501002556809626410641159285133719498846151067079654821397323531180673878913228295499989009759025917389418323081583626213804959900433346809732025230658271691377392523
      641051495059441277102366334209831924181539830863614865274932314318451904261981864734965692082796274303509478813968665026282340806144316009696608028146075761746473380962538218161175310986647121582 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0585) (Segment.single tile1_0586)) (Segment.append (Segment.single tile1_0587) (Segment.single tile1_0588))) (Segment.append (Segment.append (Segment.single tile1_0589) (Segment.single tile1_0590)) (Segment.append (Segment.single tile1_0591) (Segment.single tile1_0592)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0593) (Segment.single tile1_0594)) (Segment.append (Segment.single tile1_0595) (Segment.single tile1_0596))) (Segment.append (Segment.append (Segment.single tile1_0597) (Segment.single tile1_0598)) (Segment.append (Segment.single tile1_0599) (Segment.single tile1_0600))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0601) (Segment.single tile1_0602)) (Segment.append (Segment.single tile1_0603) (Segment.single tile1_0604))) (Segment.append (Segment.append (Segment.single tile1_0605) (Segment.single tile1_0606)) (Segment.append (Segment.single tile1_0607) (Segment.single tile1_0608)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0609) (Segment.single tile1_0610)) (Segment.append (Segment.single tile1_0611) (Segment.single tile1_0612))) (Segment.append (Segment.append (Segment.single tile1_0613) (Segment.single tile1_0614)) (Segment.append (Segment.single tile1_0615) (Segment.single tile1_0616)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0617) (Segment.single tile1_0618)) (Segment.append (Segment.single tile1_0619) (Segment.single tile1_0620))) (Segment.append (Segment.append (Segment.single tile1_0621) (Segment.single tile1_0622)) (Segment.append (Segment.single tile1_0623) (Segment.single tile1_0624)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0625) (Segment.single tile1_0626)) (Segment.append (Segment.single tile1_0627) (Segment.single tile1_0628))) (Segment.append (Segment.append (Segment.single tile1_0629) (Segment.single tile1_0630)) (Segment.append (Segment.single tile1_0631) (Segment.single tile1_0632))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0633) (Segment.single tile1_0634)) (Segment.append (Segment.single tile1_0635) (Segment.single tile1_0636))) (Segment.append (Segment.append (Segment.single tile1_0637) (Segment.single tile1_0638)) (Segment.append (Segment.single tile1_0639) (Segment.single tile1_0640)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0641) (Segment.single tile1_0642)) (Segment.append (Segment.single tile1_0643) (Segment.single tile1_0644))) (Segment.append (Segment.append (Segment.single tile1_0645) (Segment.single tile1_0646)) (Segment.append (Segment.single tile1_0647) (Segment.append (Segment.single tile1_0648) (Segment.single tile1_0649))))))))

end Wits.Gaussian.Reference.Rule.Block

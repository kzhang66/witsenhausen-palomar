/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M

@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower45_44
private theorem trial0 : blockTotal (blockTerm 45 70985569093854257152 690) 138 = 3154014912706897692818859833368 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 45 70985569093854257152 690) (138+x)) 138 = 55792856993638406279595371671112 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 45 70985569093854257152 690) (276+x)) 138 = 616967447217826573838336250503026 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 45 70985569093854257152 690) (414+x)) 138 = 3760574530922762841747842992814934 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 45 70985569093854257152 690) (552+x)) 138 = 4662916381253472189251787451016412 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 45 899278773593340672 40 735 (fun _ => (690,70985569093854257152))) (0+x)) 100 = 37653175007443500915754975642615153703663264594653232681083 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 735 (fun _ => (690,70985569093854257152))) (0+x)) (100+x)) 100 = 570454407085789457593808379174007912755465680926258442759154 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 735 (fun _ => (690,70985569093854257152))) (0+x)) (200+x)) 100 = 6849379318415533490825474942565041321593953273513758746620433 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 735 (fun _ => (690,70985569093854257152))) (0+x)) (300+x)) 100 = 65872800396567450815045820824235600416670663118912263261003529 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 735 (fun _ => (690,70985569093854257152))) (0+x)) (400+x)) 100 = 518219439311999712148745552434595885554526880527783658488582022 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 45 899278773593340672 40 735 (fun _ => (690,70985569093854257152))) (500+x)) 100 = 3501981637926544351053669372954167355271587785532109942861728364 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 735 (fun _ => (690,70985569093854257152))) (500+x)) (100+x)) 100 = 23952957705386917400937483191513040190342358113562839445934533363 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 735 (fun _ => (690,70985569093854257152))) (500+x)) (200+x)) 100 = 92760813866860540315895221786979071811865845552566770630069803548 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 735 (fun _ => (690,70985569093854257152))) (500+x)) (300+x)) 100 = 23417427702356050435620286479529741912138671515368323452821567878 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 735 (fun _ => (690,70985569093854257152))) (500+x)) (400+x)) 100 = 3232681716200142933267573768589696973077699989844625883987663032 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 45 899278773593340672 40 735 (fun _ => (690,70985569093854257152))) (1000+x)) 100 = 353627618160231714378971659186215157523555588464018503312395195 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 735 (fun _ => (690,70985569093854257152))) (1000+x)) (100+x)) 100 = 30437342356071380421695479464976008083019577571306085545386239 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 735 (fun _ => (690,70985569093854257152))) (1000+x)) (200+x)) 100 = 2049517447692007865428538658412921380888060548972838852890014 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 735 (fun _ => (690,70985569093854257152))) (1000+x)) (300+x)) 100 = 107875324356535923745565181006970238346639205183996959334136 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 735 (fun _ => (690,70985569093854257152))) (1000+x)) (400+x)) 100 = 4437060916983631978899281225217857732681665830670237151834 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 45 899278773593340672 40 735 (fun _ => (690,70985569093854257152))) (1500+x)) 100 = 142587363012363843672675461985640877924852846606307461525 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 735 (fun _ => (690,70985569093854257152))) (1500+x)) (100+x)) 100 = 3579271861190401052692580431856643538133193874431984738 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 735 (fun _ => (690,70985569093854257152))) (1500+x)) (200+x)) 100 = 70170634072698554589754261035073995900282680668791395 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 735 (fun _ => (690,70985569093854257152))) (1500+x)) (300+x)) 100 = 1074201583551582198676149883358821190371165761075883 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 735 (fun _ => (690,70985569093854257152))) (1500+x)) (400+x)) 100 = 12838441170385509901214674782136667725319381803071 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower45_44
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower48_44
private theorem trial0 : blockTotal (blockTerm 48 59589334349127401472 680) 136 = 3423912367340847747892239964953 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 48 59589334349127401472 680) (136+x)) 136 = 58637648149121206474548720982861 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 48 59589334349127401472 680) (272+x)) 136 = 636656130454689220269988259116448 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 48 59589334349127401472 680) (408+x)) 136 = 3860235403836718378763003030780397 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 48 59589334349127401472 680) (544+x)) 136 = 4441102580776473538495791837726945 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 48 830103483316929792 40 722 (fun _ => (680,59589334349127401472))) (0+x)) 100 = 37751155349449972915956041898042175366608689412692886341327 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 48 830103483316929792 40 722 (fun _ => (680,59589334349127401472))) (0+x)) (100+x)) 100 = 572940017505855121980379914398724891127415809355008988797671 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 48 830103483316929792 40 722 (fun _ => (680,59589334349127401472))) (0+x)) (200+x)) 100 = 6900114137350035045317650347175635356750975168382219999582682 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 48 830103483316929792 40 722 (fun _ => (680,59589334349127401472))) (0+x)) (300+x)) 100 = 66725253734110749877933433622019761563569837793548199012329168 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 48 830103483316929792 40 722 (fun _ => (680,59589334349127401472))) (0+x)) (400+x)) 100 = 530567785568955947923384813034406873556988494010774570736183534 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 48 830103483316929792 40 722 (fun _ => (680,59589334349127401472))) (500+x)) 100 = 3674489638304397884322156026360355248795663996105667757885450083 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 48 830103483316929792 40 722 (fun _ => (680,59589334349127401472))) (500+x)) (100+x)) 100 = 27494641669389111405160056385950142378052390667838668818892421211 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 48 830103483316929792 40 722 (fun _ => (680,59589334349127401472))) (500+x)) (200+x)) 100 = 73908228900818272190188424364255100993362104082042068062590559673 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 48 830103483316929792 40 722 (fun _ => (680,59589334349127401472))) (500+x)) (300+x)) 100 = 13140483042687662686756479835343191223022644347336432031120032759 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 48 830103483316929792 40 722 (fun _ => (680,59589334349127401472))) (500+x)) (400+x)) 100 = 1568410421193483137686676004500896579330381141337926698382903742 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 48 830103483316929792 40 722 (fun _ => (680,59589334349127401472))) (1000+x)) 100 = 148341382995124416863397784117849463554986093609986799708445966 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 48 830103483316929792 40 722 (fun _ => (680,59589334349127401472))) (1000+x)) (100+x)) 100 = 11019330074974702984478126039879657962080039598300218846186243 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 48 830103483316929792 40 722 (fun _ => (680,59589334349127401472))) (1000+x)) (200+x)) 100 = 640070942652673734821080037588801968598194122589930585328946 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 48 830103483316929792 40 722 (fun _ => (680,59589334349127401472))) (1000+x)) (300+x)) 100 = 29057034560577216412301256793731020534642577904308326642118 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 48 830103483316929792 40 722 (fun _ => (680,59589334349127401472))) (1000+x)) (400+x)) 100 = 1030676317488562335051712922123674963928090715407297534001 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 48 830103483316929792 40 722 (fun _ => (680,59589334349127401472))) (1500+x)) 100 = 28559766033485083769621070697170713380301537941414125498 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 48 830103483316929792 40 722 (fun _ => (680,59589334349127401472))) (1500+x)) (100+x)) 100 = 618110365776872697714925185355748351708442097488443651 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 48 830103483316929792 40 722 (fun _ => (680,59589334349127401472))) (1500+x)) (200+x)) 100 = 10446663176784502099085122314197254599408273080146509 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 48 830103483316929792 40 722 (fun _ => (680,59589334349127401472))) (1500+x)) (300+x)) 100 = 137852365362397064154668647760076848758413621662107 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 48 830103483316929792 40 722 (fun _ => (680,59589334349127401472))) (1500+x)) (400+x)) 100 = 1420053717654822483889808486470875658190880149325 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower48_44
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower60_44
private theorem trial0 : blockTotal (blockTerm 60 76514219867785101312 620) 124 = 4019888266362623204604480704864 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 60 76514219867785101312 620) (124+x)) 124 = 56333092303665419690082068315283 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 60 76514219867785101312 620) (248+x)) 124 = 541456660580690314834654074267115 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 60 76514219867785101312 620) (372+x)) 124 = 3351013314266046719951957516068331 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 60 76514219867785101312 620) (496+x)) 124 = 5050817859728470461638709514186226 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 60 876220343501203712 33 654 (fun _ => (620,76514219867785101312))) (0+x)) 100 = 71553549597057685026341950403597655252114681898604920831192 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 60 876220343501203712 33 654 (fun _ => (620,76514219867785101312))) (0+x)) (100+x)) 100 = 1020332537817147727072018866606293269857679503157698670766454 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 60 876220343501203712 33 654 (fun _ => (620,76514219867785101312))) (0+x)) (200+x)) 100 = 11688099939486721121248897275213949056097079958967682291771522 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 60 876220343501203712 33 654 (fun _ => (620,76514219867785101312))) (0+x)) (300+x)) 100 = 109827227124903627104022924897289098796149141701819661914011857 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 60 876220343501203712 33 654 (fun _ => (620,76514219867785101312))) (0+x)) (400+x)) 100 = 887280021188957912414081037639681101756269218789362399532914911 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 60 876220343501203712 33 654 (fun _ => (620,76514219867785101312))) (500+x)) 100 = 7165013914889808368060635392324257129383391871987920006128872932 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 60 876220343501203712 33 654 (fun _ => (620,76514219867785101312))) (500+x)) (100+x)) 100 = 50531906801006751132949551909964394816325281229152129412249309415 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 60 876220343501203712 33 654 (fun _ => (620,76514219867785101312))) (500+x)) (200+x)) 100 = 13162898145312182515505431610075610669388134297520873658915052821 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 60 876220343501203712 33 654 (fun _ => (620,76514219867785101312))) (500+x)) (300+x)) 100 = 1103036910293331148524697212869845773834146945333894625762409238 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 60 876220343501203712 33 654 (fun _ => (620,76514219867785101312))) (500+x)) (400+x)) 100 = 73784350849367063196260569169455729757694888342794339465724163 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 60 876220343501203712 33 654 (fun _ => (620,76514219867785101312))) (1000+x)) 100 = 3875519457197663059892512248881313896702737815375466910805985 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 60 876220343501203712 33 654 (fun _ => (620,76514219867785101312))) (1000+x)) (100+x)) 100 = 159402528423253874510900774694630826391418465917258625283840 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 60 876220343501203712 33 654 (fun _ => (620,76514219867785101312))) (1000+x)) (200+x)) 100 = 5122481851572877980555583317851807638822595915744920503052 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 60 876220343501203712 33 654 (fun _ => (620,76514219867785101312))) (1000+x)) (300+x)) 100 = 128586109894539177249712204295826496346900927733254048169 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 60 876220343501203712 33 654 (fun _ => (620,76514219867785101312))) (1000+x)) (400+x)) 100 = 2520895087366546474554965559594313821443971025669566240 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 60 876220343501203712 33 654 (fun _ => (620,76514219867785101312))) (1500+x)) 100 = 38590922413175752760618613373168684542248763158210174 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 60 876220343501203712 33 654 (fun _ => (620,76514219867785101312))) (1500+x)) (100+x)) 100 = 461223755260862225910054293732321162932697832296804 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 60 876220343501203712 33 654 (fun _ => (620,76514219867785101312))) (1500+x)) (200+x)) 100 = 4302935191855056284549363721074675717476638425813 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 60 876220343501203712 33 654 (fun _ => (620,76514219867785101312))) (1500+x)) (300+x)) 100 = 31331383375243179344187186241813402976932996743 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 60 876220343501203712 33 654 (fun _ => (620,76514219867785101312))) (1500+x)) (400+x)) 100 = 178033579409814210815215839884160345570033346 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower60_44
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower45_44 : Quote := ⟨45,44,40,899278773593340672,340908833804017994,735,343,78,70985569093854257152⟩
theorem lower45_44_ok : Good lower45_44 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower45_44) (h:=690) (by decide +kernel) Acc.Rows40Orders.lower45_44.trialOK_here Acc.Rows40Orders.lower45_44.pricing⟩

def lower48_44 : Quote := ⟨48,44,40,830103483316929792,277976496167577229,722,336,76,59589334349127401472⟩
theorem lower48_44_ok : Good lower48_44 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower48_44) (h:=680) (by decide +kernel) Acc.Rows40Orders.lower48_44.trialOK_here Acc.Rows40Orders.lower48_44.pricing⟩

def lower60_44 : Quote := ⟨60,44,33,876220343501203712,168446945104425232,654,346,64,76514219867785101312⟩
theorem lower60_44_ok : Good lower60_44 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower60_44) (h:=620) (by decide +kernel) Acc.Rows40Orders.lower60_44.trialOK_here Acc.Rows40Orders.lower60_44.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack

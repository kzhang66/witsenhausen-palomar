/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.BP_V14CP94Depot033_M

@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower40_68
private theorem trial0 : blockTotal (blockTerm 40 111327533003835523072 740) 148 = 3143765002425224902276526069748 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 40 111327533003835523072 740) (148+x)) 148 = 65139148490027815974128968941490 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 40 111327533003835523072 740) (296+x)) 148 = 789202525873272590303086486155444 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 40 111327533003835523072 740) (444+x)) 148 = 5088768514436140895975822874887011 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 40 111327533003835523072 740) (592+x)) 148 = 7876729839827370044536597368768032 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 40 1175979934698984192 40 790 (fun _ => (740,111327533003835523072))) (0+x)) 100 = 37379286409005301388433769080724587948600744932778832440503 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 40 1175979934698984192 40 790 (fun _ => (740,111327533003835523072))) (0+x)) (100+x)) 100 = 563552891873221038383566878457982405609768616189049430831244 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 40 1175979934698984192 40 790 (fun _ => (740,111327533003835523072))) (0+x)) (200+x)) 100 = 6710136826960644282937305530996347977201838088636863918281258 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 40 1175979934698984192 40 790 (fun _ => (740,111327533003835523072))) (0+x)) (300+x)) 100 = 63581422738014067765751489961913851417299597272794387439028645 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 40 1175979934698984192 40 790 (fun _ => (740,111327533003835523072))) (0+x)) (400+x)) 100 = 486328206405035127997390532265832559491522513787652586140698663 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 40 1175979934698984192 40 790 (fun _ => (740,111327533003835523072))) (500+x)) 100 = 3094302250711255887571619913221974372253486954424952189070024894 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 40 1175979934698984192 40 790 (fun _ => (740,111327533003835523072))) (500+x)) (100+x)) 100 = 17724652000583902177792664128662508431467024106918436072087538364 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 40 1175979934698984192 40 790 (fun _ => (740,111327533003835523072))) (500+x)) (200+x)) 100 = 128074965188198537745508907224017260189546035912632867817983324738 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 40 1175979934698984192 40 790 (fun _ => (740,111327533003835523072))) (500+x)) (300+x)) 100 = 128316028640061398889001269915538292587602121147882271561438946868 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 40 1175979934698984192 40 790 (fun _ => (740,111327533003835523072))) (500+x)) (400+x)) 100 = 23205331194124495005125930790298497076718027483981394023651086617 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 40 1175979934698984192 40 790 (fun _ => (740,111327533003835523072))) (1000+x)) 100 = 3206486004220733688134238325772167141980453406286678977254485740 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 40 1175979934698984192 40 790 (fun _ => (740,111327533003835523072))) (1000+x)) (100+x)) 100 = 351724469811910507836413123744405437265673393148391013494388514 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 40 1175979934698984192 40 790 (fun _ => (740,111327533003835523072))) (1000+x)) (200+x)) 100 = 30275279986440270187066389513308862262809039471401351620270253 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 40 1175979934698984192 40 790 (fun _ => (740,111327533003835523072))) (1000+x)) (300+x)) 100 = 2038574151450427555487895651169099748832240467834971562091033 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 40 1175979934698984192 40 790 (fun _ => (740,111327533003835523072))) (1000+x)) (400+x)) 100 = 107298752967006961274640898878597994744817940014956599401744 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 40 1175979934698984192 40 790 (fun _ => (740,111327533003835523072))) (1500+x)) 100 = 4413340691011525221530217727423582790986200970278387747526 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 40 1175979934698984192 40 790 (fun _ => (740,111327533003835523072))) (1500+x)) (100+x)) 100 = 141825071756247241445038802322867131343941755678063069535 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 40 1175979934698984192 40 790 (fun _ => (740,111327533003835523072))) (1500+x)) (200+x)) 100 = 3560136473397378543792874695683559078026409510424008176 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 40 1175979934698984192 40 790 (fun _ => (740,111327533003835523072))) (1500+x)) (300+x)) 100 = 69795489734279933234629417184021722331564552471013598 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 40 1175979934698984192 40 790 (fun _ => (740,111327533003835523072))) (1500+x)) (400+x)) 100 = 1068458715378452056562708362787215887357440296856304 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower40_68
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower42_69
private theorem trial0 : blockTotal (blockTerm 42 95820495652119838720 735) 147 = 3387057188264531833689489303117 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 42 95820495652119838720 735) (147+x)) 147 = 69106531228081503680365957332504 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 42 95820495652119838720 735) (294+x)) 147 = 830775070673585824274167991449267 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 42 95820495652119838720 735) (441+x)) 147 = 5346147117613747497235452421126861 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 42 95820495652119838720 735) (588+x)) 147 = 7781509208156984043789548275531947 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 42 1129863074514710272 40 783 (fun _ => (735,95820495652119838720))) (0+x)) 100 = 37415386056528509806155763619016250295285970193350611885980 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 42 1129863074514710272 40 783 (fun _ => (735,95820495652119838720))) (0+x)) (100+x)) 100 = 564458636238550514359996562841451212160378810554473562929301 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 42 1129863074514710272 40 783 (fun _ => (735,95820495652119838720))) (0+x)) (200+x)) 100 = 6728275910897263977699425298290204664019659027571769757316947 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 42 1129863074514710272 40 783 (fun _ => (735,95820495652119838720))) (0+x)) (300+x)) 100 = 63875997463314474084402170737402946775724241327635064874465413 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 42 1129863074514710272 40 783 (fun _ => (735,95820495652119838720))) (0+x)) (400+x)) 100 = 490325928037122410767463846510624125027160969771640413718592076 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 42 1129863074514710272 40 783 (fun _ => (735,95820495652119838720))) (500+x)) 100 = 3142669463933495945621138426278831625252823143284365243503785431 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 42 1129863074514710272 40 783 (fun _ => (735,95820495652119838720))) (500+x)) (100+x)) 100 = 18347936643462862623066735670920232931700520529174702495330468553 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 42 1129863074514710272 40 783 (fun _ => (735,95820495652119838720))) (500+x)) (200+x)) 100 = 129592935426445510325924283157820158792123759892796577810016637224 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 42 1129863074514710272 40 783 (fun _ => (735,95820495652119838720))) (500+x)) (300+x)) 100 = 94404997750310756551310770149259553650739676540321699437759007779 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 42 1129863074514710272 40 783 (fun _ => (735,95820495652119838720))) (500+x)) (400+x)) 100 = 15377504067992820394588432134189145434691820127200221868447213173 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 42 1129863074514710272 40 783 (fun _ => (735,95820495652119838720))) (1000+x)) 100 = 1933069934392514104515296979466824045305855122428493040567409807 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 42 1129863074514710272 40 783 (fun _ => (735,95820495652119838720))) (1000+x)) (100+x)) 100 = 192442477571207832644764419461625837918785633447639188743871926 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 42 1129863074514710272 40 783 (fun _ => (735,95820495652119838720))) (1000+x)) (200+x)) 100 = 15016102406910165035900798526290963350662553840079535909399455 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 42 1129863074514710272 40 783 (fun _ => (735,95820495652119838720))) (1000+x)) (300+x)) 100 = 916271170899615955934390586897276296428421069936056316206662 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 42 1129863074514710272 40 783 (fun _ => (735,95820495652119838720))) (1000+x)) (400+x)) 100 = 43698423648137656461810657304247930093228908338977632853621 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 42 1129863074514710272 40 783 (fun _ => (735,95820495652119838720))) (1500+x)) 100 = 1628448879756832733030617424164077822442159013338662194637 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 42 1129863074514710272 40 783 (fun _ => (735,95820495652119838720))) (1500+x)) (100+x)) 100 = 47409008102010116048030570739880685874292711212104114482 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 42 1129863074514710272 40 783 (fun _ => (735,95820495652119838720))) (1500+x)) (200+x)) 100 = 1078059821741606281858129792182778268333171429774292328 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 42 1129863074514710272 40 783 (fun _ => (735,95820495652119838720))) (1500+x)) (300+x)) 100 = 19144345422901341564047245419842464640535149510455171 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 42 1129863074514710272 40 783 (fun _ => (735,95820495652119838720))) (1500+x)) (400+x)) 100 = 265447084760688318434077740939702059034722783058598 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower42_69
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower40_68 : Quote := ⟨40,68,40,1175979934698984192,702279390059099245,790,361,88,111327533003835523072⟩
theorem lower40_68_ok : Good lower40_68 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower40_68) (h:=740) (by decide +kernel) Acc.Rows40Orders.lower40_68.trialOK_here Acc.Rows40Orders.lower40_68.pricing⟩

def lower42_69 : Quote := ⟨42,69,40,1129863074514710272,607753499018245845,783,355,87,95820495652119838720⟩
theorem lower42_69_ok : Good lower42_69 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower42_69) (h:=735) (by decide +kernel) Acc.Rows40Orders.lower42_69.trialOK_here Acc.Rows40Orders.lower42_69.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack

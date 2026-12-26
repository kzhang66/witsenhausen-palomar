/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP49Basis_M
public import WitsBenchmark.CP49Moment
public import WitsBenchmark.V14BridgeMatrixRays
public import WitsBenchmark.V14BridgeMatrixBudget_T

@[expose] public section

-- V14NewActionsEight cc797f6e343ba802862bc505cb53f9a999f618f2782eb46c7137aa577db2696c
section

/-! Three checked central samples and eight outer force measurements.
The integer matrix acts on a Chebyshev expansion of the divided difference.
The center, all residuals and the interpolation budget are checked below. -/

noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.PanelEight
open V13.FixedPath Wide
open PanelTen (B atom atom_bound basis)
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 3200
set_option Elab.async false


def idx : Fin 11 → Fin 29 := ![1, 4, 7, 10, 18, 21, 24, 27, 14, 14, 14]
def row : Fin 11 → Fin 7 := ![3, 3, 3, 3, 3, 3, 3, 3, 6, 3, 0]
def grid : Fin 11 → ℤ := ![12918256, 11712597, 9192391, 5640492, -5640492, -9192391, -11712597, -12918256, 1750, 0, -1750]
def sample : Fin 11 → ℤ := ![54967958163791068970697796, 49837809795500218331167518, 39114186095075308270292798, 24000643275372747054452958, -24000658056034145707654853, -39114225352050451930904611, -49837873528776717829988359, -54968035693403766656619100, 7446360838096074859990, -965224414432, -7446360841449297737186]
def E (j : Fin 11) : ℤ := if j.val < 8 then 28000100000 else 152
def M : Fin 29 → Fin 11 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
![8403080619910330579886960667113786358269973923460, 13091862547441444376874271363191666826628061708695, 13463156381113669551775933410387870171861510702372, 29623340311212109285683441988405421653794798973152, -29623340311212109285683441988405421653794798973152, -13463156381113669551775933410387870171861510702372, -13091862547441444376874271363191666826628061708695, -8403080619910330579886960667113786358269973923460, 55576189587299059855088592873300035156658780903878359, 0, -55576189587299059855088592873300035156658780903878359],
![16912510203439638067499445341656708483591492803261, 22961848267932168945093840457021705735113079218002, 20234788297135268097654340470683775155216848459736, 23135393050383215282331076181818267109301563760397, 23135393050383215282331076181818267109301563760397, 20234788297135268097654340470683775155216848459736, 22961848267932168945093840457021705735113079218002, 16912510203439638067499445341656708483591492803261, 10351505256274451984267939318839545155887930537520557232, -20703177001628541749116663795083992672688827521009597254, 10351505256274451984267939318839545155887930537520557232],
![16806167438740158086888096324469169484753391146108, 15192101849338267890835961959061444735662068322538, 1690008134617516933904268633631844053636818722893, -39170526865879276612249010660666769294685198565073, 39170526865879276612249010660666769294685198565073, -1690008134617516933904268633631844053636818722893, -15192101849338267890835961959061444735662068322538, -16806167438740158086888096324469169484753391146108, -108365435451754998022105048237681731232886195893808876, 0, 108365435451754998022105048237681731232886195893808876],
![15610341067012794112360398583563256528024908233918, 7017937348277287850247864638668379770387664633023, -22793994802540910713030414661095275606765311020191, -46479100154868870668168584447848135678454035842611, -46479100154868870668168584447848135678454035842611, -22793994802540910713030414661095275606765311020191, 7017937348277287850247864638668379770387664633023, 15610341067012794112360398583563256528024908233918, -53223360700760918476001090301907852903213723344573200662, 106446814691154921191401017785287479229977420302694393046, -53223360700760918476001090301907852903213723344573200662],
![14218199046026677239075656470070452057199984075777, -2546213859858188376536025247788621828969260689038, -33925594700298108437021863473158038150582816282001, -1162548917310973549726305528473511706735503209999, 1162548917310973549726305528473511706735503209999, 33925594700298108437021863473158038150582816282001, 2546213859858188376536025247788621828969260689038, -14218199046026677239075656470070452057199984075777, 94036069109242443047797062387168078528174808839500707, 0, -94036069109242443047797062387168078528174808839500707],
![13006001669109263756340179425569571351851627061613, -12670129117688844589932056833187558489162639885491, -23162083698618346447660662117735073894077268831725, 41120439318739245791953059059748637654605713846287, 41120439318739245791953059059748637654605713846287, -23162083698618346447660662117735073894077268831725, -12670129117688844589932056833187558489162639885491, 13006001669109263756340179425569571351851627061613, 70738329478613342790931452719249797448109942186036212086, -141476695545683028664499926839538663687373130806936805540, 70738329478613342790931452719249797448109942186036212086],
![11630240815201132172604968284612727717182383985522, -20284573262211812866156965378091700939875488300944, 1169451664540262233889887856987448358544225618412, 36845550304054691392117827682633467506997394302963, -36845550304054691392117827682633467506997394302963, -1169451664540262233889887856987448358544225618412, 20284573262211812866156965378091700939875488300944, -11630240815201132172604968284612727717182383985522, -74991134249615773834853978962754671522914439789414034, 0, 74991134249615773834853978962754671522914439789414034],
![8777880529680294946247657559538617557159238934144, -19935589756231531517873424098518398093539879984588, 17317999924985503458852401450952729274797581188133, 6983149561761986331782727603787374257304174120132, 6983149561761986331782727603787374257304174120132, 17317999924985503458852401450952729274797581188133, -19935589756231531517873424098518398093539879984588, 8777880529680294946247657559538617557159238934144, -135687785613953193888922897547423876703955835445585503275, 271375544941025867385339357076122721887265679448942490907, -135687785613953193888922897547423876703955835445585503275],
![5815129618618198330646336292995749742737259293930, -15638123471952520574096836695144344284001575958724, 23321906281373186554667602208570214720084360863982, -30785796575143616036959393715350105322485065735084, 30785796575143616036959393715350105322485065735084, -23321906281373186554667602208570214720084360863982, 15638123471952520574096836695144344284001575958724, -5815129618618198330646336292995749742737259293930, 38459807353551452403220891161525166256464791784833322, 0, -38459807353551452403220891161525166256464791784833322],
![2925963266327768171586101553063538400833067978413, -8678502518928243132725341657229241119284667929043, 16491072978610865508803902527177792554793235581024, -35476989904149053706704319259698566117309080001895, -35476989904149053706704319259698566117309080001895, 16491072978610865508803902527177792554793235581024, -8678502518928243132725341657229241119284667929043, 2925963266327768171586101553063538400833067978413, 142850713027476823211963310028522046095440655200809480399, -285701376578041290146600301977730418817928748466730217795, 142850713027476823211963310028522046095440655200809480399],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def Q : Fin 29 → Fin 29 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 86695283051473061, 0, 715016069837441, 0, 3353607074295, 0, 8814533651, 0, 16018906, 0, 416036, 0, 3687, 0, 26, 0, 1, 0],
![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 6034190696032578, 0, 89827575711778, 0, 834410349359, 0, 6220283337, 0, 40698404, 0, 243942, 0, 1373, 0, 8, 0, 1],
![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 359057972134717734, 0, 4193957546191114, 0, 32381378744246, 0, 209022400725, 0, 1220220760, 0, 6673811, 0, 34849, 0, 176, 0, 1, 0],
![0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 6901950084265989, 0, 107127849921650, 0, 1017974258980, 0, 7604344083, 0, 49109887, 0, 287852, 0, 1576, 0, 9, 0, 1],
![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 146690277234225786, 0, 897716010140371, 0, 1059093852559, 0, 24957417214, 0, 290852665, 0, 2183146, 0, 13632, 0, 77, 0, 1, 0],
![0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 12911307035384731, 0, 186870985992193, 0, 1620690463535, 0, 11035841973, 0, 65266662, 0, 352370, 0, 1787, 0, 9, 0, 1],
![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 543961262938371326, 0, 6647592502207819, 0, 50926492730553, 0, 314606951158, 0, 1717352311, 0, 8659000, 0, 41340, 0, 190, 0, 1, 0],
![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 15729049659075404, 0, 169040813983635, 0, 1122373983574, 0, 5869782082, 0, 26125142, 0, 100836, 0, 327, 0, 1, 0, 1],
![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 59990504197589686, 0, 1446336687326766, 0, 16391908620609, 0, 133998271736, 0, 913501810, 0, 5556360, 0, 31285, 0, 167, 0, 1, 0],
![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 40832565841245874, 0, 539846376053017, 0, 4480337566681, 0, 30014347319, 0, 177785951, 0, 973149, 0, 5046, 0, 26, 0, 1],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1196396137071514130, 0, 15164321037381442, 0, 121464631892651, 0, 789520107303, 0, 4556835138, 0, 24386663, 0, 123963, 0, 608, 0, 3, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38882874454824210, 0, 533910469857805, 0, 4554923695975, 0, 31157847092, 0, 187589714, 0, 1040244, 0, 5451, 0, 28, 0, 1],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1263693419781787, 0, 18686866445024, 0, 169182880137, 0, 1215156037, 0, 7620833, 0, 43752, 0, 237, 0, 2, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41070036142909, 0, 650703385140, 0, 6231569419, 0, 46897429, 0, 305954, 0, 1817, 0, 11, 0, 1],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1334776174645, 0, 22557717352, 0, 227841757, 0, 1793137, 0, 12154, 0, 75, 0, 1, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43380225676, 0, 778946178, 0, 8276017, 0, 67990, 0, 479, 0, 4, 0, 1],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1409857335, 0, 26804913, 0, 298857, 0, 2559, 0, 19, 0, 1, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45820364, 0, 919558, 0, 10736, 0, 96, 0, 1, 0, 1],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1489162, 0, 31459, 0, 384, 0, 4, 0, 1, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48398, 0, 1074, 0, 14, 0, 1, 0, 1],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1573, 0, 37, 0, 1, 0, 1, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 52, 0, 2, 0, 1, 0, 1],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 1, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
def C : Fin 29 → ℤ := ![1000000000000000, 124579565995272604, 53804905136000537, 405085926859117895, 59798654628509570, 177626898816605206, 64906924959782490, 590821163084758338, 47412493541556548, 104767771080993687, 78846198207125480, 1212682716842241901, 40421371194860520, 2282550691927809, 1041727018302680, 1001357563539121, 1000044167516345, 1000001436963684, 1000000046750756, 1000000001521010, 1000000000049488, 1000000000001612, 1000000000000056, 1000000000000004, 1000000000000003, 1000000000000002, 1000000000000002, 1000000000000001, 1000000000000001]

theorem outer_codes : ∀ j : Fin 11, j.val < 8 →
    grid j = 13*meshW (idx j) ∧ sample j = valuesW (idx j) ∧ idx j ≠ 14 := by decide +kernel

theorem inner_codes : ∀ j : Fin 11, ¬j.val < 8 →
    grid j * 3 = 1750*(((row j).val:ℤ)-3) ∧
    |lineValues endRow (row j)*10^36 - sample j*(d430:ℤ)| ≤ (d430:ℤ) := by decide +kernel

theorem grid_size : ∀ j, |grid j| ≤ 13000000 := by decide +kernel

def test (i k : Fin 29) : Prop :=
  |(∑ j, M i j * (grid j)^k.val) - B i k*(13000000)^k.val|
    *7000*65^k.val*10^30 ≤ Q i k * (10^50*(13000000)^k.val) * 1000^k.val

instance (i k : Fin 29) : Decidable (test i k) := by unfold test;infer_instance

theorem residual : ∀ i k, test i k := by decide +kernel

theorem data_OK : ∀ i, |(∑ j, M i j * sample j) -
    (if i=1 then (55316:ℤ)*10^71 else 0)| ≤ 10^71 := by decide +kernel

theorem cap_OK : ∀ i, ((∑ k, Q i k) + 10^15)*10^44 + (∑ j, |M i j| * E j) ≤
    C i * 10^44 := by decide +kernel

theorem full_OK : (∑ i, C i) ≤ 3*10^18 := by decide +kernel

end Wits.Gaussian.V14.Inward.Reach.Joint.PanelEight

end

noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.PanelEight
open V13.FixedPath Wide
open PanelTen (B atom atom_bound basis)
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

def mapped (p : Fin 29 → ℝ) (i : Fin 29) := ∑ k, p k * ((B i k:ℝ)/10^50)

theorem exact_mapped (p : Fin 29 → ℝ) (r : ℝ) :
    (∑ i, mapped p i * atom i r) = poly p r - poly p 0 := by
  simp only [mapped,Finset.sum_mul]
  rw [Finset.sum_comm,poly,poly,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_assoc,← Finset.mul_sum,basis, ← mul_sub]

end Wits.Gaussian.V14.Inward.Reach.Joint.PanelEight

end

noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.PanelEight
open V13.FixedPath Wide
open PanelTen (B atom atom_bound basis)
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

def arg (j : Fin 11) : ℝ := (grid j:ℝ)/13000000
def obs (j : Fin 11) : ℝ := (sample j:ℝ)/10^36
def allowance (j : Fin 11) : ℝ := (E j:ℝ)/10^24

theorem argument (j : Fin 11) : |arg j| ≤ 1 := by
  have h : |(grid j:ℝ)| ≤ 13000000 := by exact_mod_cast grid_size j
  rw [arg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<13000000),
    div_le_iff₀ (by norm_num),one_mul]
  exact h

def Check8 : Prop := ∀ j : Fin 11, j.val < 8 →
  |truncForce (pinned+0.00026*rW (idx j))-yW (idx j)| ≤ 2.8e-14

def A (i : Fin 29) (j : Fin 11) : ℝ := (M i j:ℝ)/10^50
def recover (q : Fin 11 → ℝ) (i : Fin 29) := ∑ j, A i j*q j
def err (i k : Fin 29) : ℝ := (Q i k:ℝ)/10^30
def cap (i : Fin 29) : ℝ := (C i:ℝ)/10^30

theorem weighted (i k : Fin 29) :
    |(∑ j, A i j * (arg j)^k.val) - ((B i k:ℝ)/10^50)|
      * (7000*(65/1000)^k.val) ≤ err i k := by
  have h := residual i k
  unfold test at h
  have h' : |(∑ j, (M i j:ℝ)*(grid j:ℝ)^k.val) -
      (B i k:ℝ)*(13000000)^k.val|
        *7000*65^k.val*10^30 ≤ (Q i k:ℝ) * (10^50*(13000000)^k.val) * 1000^k.val := by
    exact_mod_cast h
  simp only [A,arg,div_pow,div_mul_div_comm,←Finset.sum_div,err]
  rw [div_sub' (by positivity),abs_div,abs_of_pos (by positivity :
    (0:ℝ)<10^50*(13000000)^k.val),← mul_div_assoc (7000:ℝ),div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)]
  convert h' using 1 <;> ring_nf

theorem fit8 (i : Fin 29) : |recover obs i - Wide.slope i| ≤ 1e-15 := by
  have h : |(∑ j, (M i j:ℝ)*(sample j:ℝ)) -
    (if i=1 then (55316:ℝ)*10^71 else 0)| ≤ 10^71 := by exact_mod_cast data_OK i
  simp only [recover,A,obs,div_mul_div_comm,←Finset.sum_div,Wide.slope]
  rw [div_sub' (by positivity),abs_div,abs_of_pos (by positivity :
    (0:ℝ)<10^50*10^36),div_le_iff₀ (by positivity)]
  convert h using 1
  · split <;> ring_nf
  · norm_num

theorem budget8 (i : Fin 29) :
    (∑ k, err i k) + (∑ j, |A i j| * allowance j) + 1e-15 ≤ cap i := by
  have h : ((∑ k, (Q i k:ℝ)) + 10^15)*10^44 + (∑ j, |(M i j:ℝ)| * (E j:ℝ)) ≤
      (C i:ℝ)*10^44 := by exact_mod_cast cap_OK i
  simp only [err,A,cap,allowance,abs_div,abs_of_pos (by norm_num : (0:ℝ)<10^50),div_mul_div_comm,←Finset.sum_div]
  linarith only [h]

theorem total8 : (∑ i, cap i) ≤ 3e-12 := by
  have h : (∑ i, (C i:ℝ)) ≤ 3*10^18 := by exact_mod_cast full_OK
  simp only [cap,←Finset.sum_div]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<10^30)).mpr (by linarith only [h])

theorem retrieve8 {p : Fin 29 → ℝ} (hp : ∀ i, |p i| ≤ 7000*(65/1000)^i.val)
    (i : Fin 29) :
    |recover (fun j => poly p (arg j)) i - mapped p i| ≤ ∑ k, err i k := by
  let a (k : Fin 29) := p k * ((∑ j, A i j * (arg j)^k.val) - ((B i k:ℝ)/10^50))
  have he : ∑ k, a k = recover (fun j => poly p (arg j)) i - mapped p i := by
    simp only [a,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,recover,poly,mapped]
    rw [Finset.sum_comm]
    exact congrArg (fun x : ℝ => x - mapped p i) (Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _)
  rw [←he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  dsimp [a]
  rw [abs_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left (hp k) (abs_nonneg _)).trans (weighted i k)


open Metric
theorem disk_fine :
    DiskBound (centerRow truncForce) (cForce ∘ argumentDisk) 7000 := by
  refine ⟨?_,fun z hz => Sharper.Moment.refined (argumentDisk_bound hz),?_⟩
  · intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact ((cForce_diff (argumentDisk_bound hz)).comp z (by unfold argumentDisk;fun_prop)).differentiableWithinAt
  intro x hx
  rw [Function.comp_apply,argumentDisk,centerRow,
    show (pinned:ℂ)+0.004/3.5*(x:ℂ) = ((pinned+0.004/3.5*x:ℝ):ℂ) by push_cast;norm_num]
  rfl

theorem taylor_fine :
    ∃ p : Fin 29 → ℝ, (∀ j, |p j| ≤ 7000*(65/1000)^j.val) ∧ ∀ r : ℝ, |r| ≤ 1 →
      |truncForce (pinned+0.00026*r) - poly p r| ≤ 5e-27 := by
  let F := cForce ∘ argumentDisk
  have h : DiskBound (centerRow truncForce) F 7000 := disk_fine
  let p : Fin 29 → ℝ := fun j => (0.2275:ℝ)^j.val * tcoeff F j.val
  refine ⟨p,?_,?_⟩
  · intro j
    dsimp [p]
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (0.2275:ℝ)^j.val)]
    refine (mul_le_mul_of_nonneg_left (h.coefficient j.val) (by positivity :
      0 ≤ (0.2275:ℝ)^j.val)).trans_eq ?_
    rw [mul_left_comm,←mul_pow]
    norm_num
  intro r hr
  have he : poly p r = truncW F 29 (0.2275*r) := by
    rw [poly,truncW,←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [p]
    rw [mul_pow]
    ring
  have ht := series_tail h (x:=0.2275*r) (r:=0.2275) (by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.2275)]
    exact mul_le_of_le_one_right (by norm_num) hr) (by norm_num) 29
  rw [centerRow,show (0.004:ℝ)/3.5*(0.2275*r) = 0.00026*r by ring] at ht
  rw [he]
  exact ht.trans (by norm_num)
end Wits.Gaussian.V14.Inward.Reach.Joint.PanelEight

open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Wits.Gaussian.V14.Inward.Reach.Joint.PanelEight
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
theorem absorb_eight {a b z : ℝ} (h : a + 1.005e-7*z^2 - 2e-22*|z| ≤ b) :
    a - 6e-34 + 1e-7*z^2 ≤ b := by
  have hs := sq_nonneg (|z|-2e-13)
  nlinarith only [hs,sq_abs z,h]

theorem integrate_eight {θ : ℝ} (ht : |θ-pinned| ≤ 0.00026)
    (hf : ∀ x : ℝ, |x-pinned| ≤ 0.00026 →
      |force0 x - 2.12753846153846e-7*(x-pinned)| ≤ 1.16e-8*|x-pinned| + 2e-22) :
    phaseCost pinned - 6e-34 + 1e-7*(θ-pinned)^2 ≤ phaseCost θ := by
  let z := θ-pinned
  let x := fun t : ℝ => pinned+t*z
  let f := fun t : ℝ => phaseCost (x t) - (1.005e-7*z^2)*t^2 + 2e-22*|z| *t
  let g := fun t : ℝ => force0 (x t)*z - (1.005e-7*z^2)*(2*t) + 2e-22*|z|
  have hx : ∀ t ∈ Icc (0:ℝ) 1, |x t-pinned| ≤ 0.00026 := by
    intro t hh
    dsimp [x]
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hh.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans ht
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t := by
    intro t hh
    have h₁ : HasDerivAt x z t := by
      simpa only [x,one_mul] using (((hasDerivAt_id' t).mul_const z).const_add pinned)
    have h₂ := (phase_first_variation ((hx t hh).trans_lt (by norm_num : (0.00026:ℝ)<0.004))).comp t h₁
    have h₃ : HasDerivAt (fun s : ℝ => s^2) (2*t) t := by
      simpa using (hasDerivAt_id' t).fun_pow 2
    simpa only [f,g,Function.comp_def,mul_one] using
      (h₂.fun_sub (h₃.const_mul (1.005e-7*z^2))).fun_add ((hasDerivAt_id' t).const_mul (2e-22*|z|))
  have hg : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ g t := by
    intro t hh
    have hp := hf (x t) (hx t hh)
    rw [show x t - pinned = t*z by dsimp [x];ring, abs_mul,abs_of_nonneg hh.1] at hp
    have hm := mul_le_mul_of_nonneg_right hp (abs_nonneg z)
    rw [←abs_mul] at hm
    have hn := (abs_le.mp hm).1
    rw [add_mul,←mul_assoc _ t |z|,mul_assoc _ |z| |z|,←pow_two,sq_abs] at hn
    dsimp only [g]
    have hz : 0 ≤ t * z^2 := mul_nonneg hh.1 (sq_nonneg z)
    linear_combination hn + 1.53846153846e-10 * hz
  have h := Variation.increasing hd hg (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    (show (1:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) (by norm_num)
  have h₁ : x 1 = θ := by dsimp [x,z];ring
  have h₀ : x 0 = pinned := by dsimp [x];ring
  dsimp only [f] at h
  rw [h₀,h₁] at h
  apply absorb_eight
  change phaseCost pinned + 1.005e-7*z^2 - 2e-22*|z| ≤ phaseCost θ
  linarith only [h]

end Wits.Gaussian.V14.Inward.Reach.Joint.PanelEight

end
end


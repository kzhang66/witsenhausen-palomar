/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.W19FastA_M

@[expose] public section

/-! Fast forms of the exponential, the inverse, the logistic and the small operations of `Q`. -/
namespace W19
namespace FR
set_option autoImplicit false
open Lean in
set_option maxRecDepth 4000

noncomputable def ivsq (I : Iv) : Iv :=
  ⟨Nat.shiftRight (Nat.mul I.lo I.lo) 80,Nat.succ (Nat.shiftRight (Nat.mul I.hi I.hi) 80)⟩
theorem ivsq_eq (I : Iv) : ivsq I = I.sq := rfl
noncomputable def poly (a : ℤ) : ℤ :=
  add (mul (add (mul (add (mul (add (mul (add (mul (add (mul (add (mul (add (mul (add (mul (add (mul (add (mul (add (mul (add (mul (add (mul (add (mul (add a 295147905179352825856) a) 81667768061025231231209905783624370749440) a) 21091061830899247366488252461977759158103914293399155963330560) a) 5057798457885971416101580625179487815030832930195179837243507269465645502672404480) a) 1119598964748304228788174577505832436390153602438463115895441329156094691465180550700035807488675676160) a) 227182511246923432462989998247804042732776557496078853780189552178463812761227757054867919801765251205137223401391427420160) a) 41907776429946383852536692385683410239948512117965109792486049308277627818327052103972193125633894157676221165765452780820564646862012389785600) a) 6957558238513124578755593733628980543117788544636491823738906146677787835663316879526865727805892459651427027799158243131348598862562814962091434848398749361766400) a) 1026754369630248382779371771227853507340210427723538288234093908534691835333770768488264914659668343337040322400912107201226139051347235576595384821853009917329735357060540141876019200) a) 132581925581925195451315908850303859015458561237685422802894876662094740931948922789222472528945486502818031601549120357074209590916960932779738533235239830537401336900742783842492756821546402065049190400) a) 14674229100056276368019850386751288047962077810863015450610208590947996971587655783045139865577695041114333393804301938652243395070886237014510130524657628242083199877208594425095035407914425016353666320013339336206870118400) a) 1353458743438596815148596492280110880429289000054075615479334422629885431393303864695026174766563935566219985687416717045361436422499501352512808646399945813455137122368346703375535233080426651444439108602951795230010368630189801230064156672000) a) 99867628218145249111500938900791462242284331028877603292226531019929090033619753502763775722913506425798545132967321686774570207657839811750347665993724009030506273990800409447919175218629670177364389615731099370746909551732215173856163885393880860825179127808000) a) 5526697736965498986266881868495694289528306857302201252959032282442301525343670118104779178089491137446604720308719040053217190329832133633814712130567120981246895607184117488553062341913614198420021746055438942455385611809360139822787853749826755229011233779096531276828910813184000) a) 203899157453104617481627048491632283796896919715682839482435721534704987529830619026566822768136578052831468415043204350664426848116545619184054913606682844652617638760369191949525279750462298158333463190937501035642101857564685667921886565266505194101891936515495401271629127131232118562893162610688000) a) 3761275574382428354650024768710651743792410239003088089540116553122028562350517806207293731373145710477687673119181635684093693929268133857712461574110370583168816372560837263099228966304907170241989228080309347216668524605135182529517731765014246328876327869151098158278120434975072478395917918918338511617988449271808000
theorem poly_eq (a : ℤ) : poly a = W19.poly a := by
  simp only [poly,W19.poly,add_eq,mul_eq]
noncomputable def start (a : ℤ) : Iv :=
  let n := div (poly a) 3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000
  ⟨toN (sub n 16),toN (add n 17)⟩
theorem start_eq (a : ℤ) : start a = W19.start a := by
  simp only [start,W19.start,poly_eq,div_eq,toN_eq,sub_eq,add_eq]
noncomputable def expI (a : ℤ) : Iv :=
  let I := ivsq (ivsq (ivsq (ivsq (ivsq (ivsq (ivsq (ivsq (start a))))))))
  ⟨Nat.shiftRight I.lo 20,Nat.succ (Nat.shiftRight I.hi 20)⟩
theorem expI_eq (a : ℤ) : expI a = W19.expI a := by
  simp only [expI,W19.expI,start_eq,ivsq_eq]
  rfl

noncomputable def one : Q := ⟨Int.ofNat 72057594037927936,Int.ofNat 0,Int.ofNat 0,0,0,0⟩
theorem one_eq : one = W19.one := by simp [one,W19.one]
noncomputable def vary (P : Q) : Q := ⟨Int.ofNat 0,P.b,P.c,P.w,P.z,P.r⟩
theorem vary_eq (P : Q) : vary P = P.vary := rfl
noncomputable def straight (P : Q) : Q := ⟨P.a,P.b,Int.ofNat 0,P.w,0,0⟩
theorem straight_eq (P : Q) : straight P = P.straight := rfl

noncomputable def cube (d : ℕ) : ℕ :=
  Nat.succ (Nat.div (Nat.mul (Nat.mul (Nat.mul d d) d) (expI (Int.ofNat d)).hi)
    35917864239044270117773758448835371491064198176178176)
theorem cube_eq (d : ℕ) : cube d = W19.cube d := by
  simp only [cube,W19.cube,expI_eq]
  rfl

section shape
variable (S : Shape)
noncomputable def half (P : Q) : Q := scale S 1 1 P
theorem half_eq (P : Q) : half S P = W19.half S P := scale_eq S 1 1 P
noncomputable def quarter (P : Q) : Q := scale S 1 2 P
theorem quarter_eq (P : Q) : quarter S P = W19.quarter S P := scale_eq S 1 2 P
noncomputable def near (k : ℤ) (q : ℕ) (P : Q) : Q := pad (scale S k q P) (Nat.succ (Nat.shiftRight (mag P) q))
theorem near_eq (k : ℤ) (q : ℕ) (P : Q) : near S k q P = S.near k q P := by
  simp only [near,Shape.near,scale_eq,mag_eq,pad_eq]
  rfl
noncomputable def sq (P : Q) : Q := qneg (scale S 1 1 (qmul S P P))
theorem sq_eq (P : Q) : sq S P = S.sq P := by
  simp only [sq,Shape.sq,qneg_eq,scale_eq,qmul_eq]
noncomputable def jet (P : Q) : Q :=
  pad (qadd (qadd one (vary P)) (scale S 1 1 (qmul S (vary P) (vary P)))) (cube (dev P))
theorem jet_eq (P : Q) : jet S P = S.jet P := by
  simp only [jet,Shape.jet,one_eq,vary_eq,qadd_eq,scale_eq,qmul_eq,cube_eq,dev_eq,pad_eq]
noncomputable def gexpAt (P : Q) : Q :=
  bif le (add P.a (Int.ofNat (dev P))) (-4035225266123964416) then ⟨Int.ofNat 0,Int.ofNat 0,Int.ofNat 0,0,0,1⟩
  else bif le P.a 4611686018427387904 && (le (-4611686018427387904) P.a &&
      Nat.ble (dev P) 4611686018427387904) then
    pad (scale S (Int.ofNat (expI P.a).hi) 60 (jet S P))
      (Nat.succ (Nat.shiftRight (Nat.mul (mag (jet S P)) (Nat.sub (expI P.a).hi (expI P.a).lo)) 60))
  else ⟨Int.ofNat 0,Int.ofNat 0,Int.ofNat 0,0,0,
    Nat.pow 2 (Nat.add (Nat.mul 2 (toN (add (div (add P.a (Int.ofNat (dev P))) 72057594037927936) 1))) 56)⟩
theorem gexpAt_eq (P : Q) : gexpAt S P = S.gexpAt P := by
  simp only [gexpAt,Shape.gexpAt,le_eq,add_eq,div_eq,toN_eq,dev_eq,expI_eq,jet_eq,mag_eq,scale_eq,pad_eq]
  rfl
noncomputable def gexp (P : Q) : Q := gexpAt S (tidy S P)
theorem gexp_eq (P : Q) : gexp S P = S.gexp P := by
  rw [gexp,tidy_eq,gexpAt_eq]
  rfl
noncomputable def first (P : Q) : ℕ := Nat.div 5192296858534827628530496329220096 (toN P.a)
theorem first_eq (P : Q) : first P = Shape.first P := by
  simp only [first,Shape.first,toN_eq]
  rfl
noncomputable def delta (P : Q) : Q := qsub (scale S (Int.ofNat (first P)) 56 P) one
theorem delta_eq (P : Q) : delta S P = S.delta P := by
  simp only [delta,Shape.delta,first_eq,scale_eq,one_eq,qsub_eq]
  rfl
noncomputable def invOK (P : Q) : Bool :=
  Nat.blt 0 (first P) && Nat.blt (mag (delta S P)) 72057594037927936
theorem invOK_eq (P : Q) : invOK S P = S.invOK P := by
  simp only [invOK,Shape.invOK,first_eq,mag_eq,delta_eq]
  rfl
noncomputable def inv (P : Q) : Q :=
  scale S (Int.ofNat (first P)) 56 (pad (qadd (qsub one (delta S P)) (qmul S (delta S P) (delta S P)))
    (Nat.succ (Nat.div (Nat.mul (Nat.mul (mag (delta S P)) (mag (delta S P))) (mag (delta S P)))
      (Nat.mul 72057594037927936 (Nat.sub 72057594037927936 (mag (delta S P)))))))
theorem inv_eq (P : Q) : inv S P = S.inv P := by
  simp only [inv,Shape.inv,first_eq,mag_eq,delta_eq,scale_eq,one_eq,qsub_eq,qadd_eq,qmul_eq,pad_eq]
  rfl
end shape

/-- `decide (t < 0)`. -/
noncomputable def isNeg (t : ℤ) : Bool := Int.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => true) t
theorem isNeg_eq (t : ℤ) : isNeg t = decide (t < 0) := by
  cases t with
  | ofNat n =>
    show false = _
    rw [eq_comm,decide_eq_false_iff_not,not_lt]
    exact Int.natCast_nonneg n
  | negSucc n =>
    show true = _
    rw [eq_comm,decide_eq_true_iff]
    exact Int.negSucc_lt_zero n
noncomputable def sig (t : ℤ) : ℤ × ℕ :=
  let I : Iv := bif Nat.ble 4035225266123964416 (abs t) then ⟨0,16⟩ else expI (zneg (abs t))
  let q : ℕ := Nat.div (Nat.mul I.hi 72057594037927936) (Nat.add 1152921504606846976 I.hi)
  (bif isNeg t then Int.ofNat q else zsub 72057594037927936 q,
    Nat.add (Nat.shiftRight (Nat.sub I.hi I.lo) 4) 4)
theorem sig_eq (t : ℤ) : sig t = W19.sig t := by
  simp only [sig,W19.sig,abs_eq,expI_eq,zneg_eq,isNeg_eq,zsub_eq]
  rfl
end FR
end W19

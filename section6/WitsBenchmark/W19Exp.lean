/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.W19Pack
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-! Exponentials, inverses and the logistic function on packed polynomials. The working
scale is `2^56`; scalar exponentials are enclosed at scale `2^60`. -/
namespace W19
open Finset
set_option autoImplicit false

theorem taylor_exp (n : ℕ) (x : ℝ) :
    |Real.exp x - ∑ m ∈ range n, x^m/m.factorial| ≤ |x|^n/n.factorial * Real.exp |x| := by
  have he : ∀ y : ℝ, Real.exp y = ∑' m : ℕ, y^m/m.factorial := fun y => by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  have hs := Real.summable_pow_div_factorial x
  have ha := Real.summable_pow_div_factorial |x|
  have h₁ : Real.exp x - ∑ m ∈ range n, x^m/m.factorial =
      ∑' i : ℕ, x^(i+n)/(i+n).factorial := by
    rw [he x,←hs.sum_add_tsum_nat_add n,add_sub_cancel_left]
  have h₂ : ∀ i : ℕ, ‖x^(i+n)/(i+n).factorial‖ ≤ |x|^n/n.factorial * (|x|^i/i.factorial) := by
    intro i
    rw [Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos (by positivity : (0:ℝ) < (i+n).factorial),
      div_mul_div_comm,←pow_add,add_comm n i]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have h := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add i n)
    rw [mul_comm (n.factorial:ℝ)]
    exact_mod_cast h
  have h₃ : Summable fun i : ℕ => |x|^n/n.factorial * (|x|^i/i.factorial) := ha.mul_left _
  rw [h₁,he |x|,←tsum_mul_left,←Real.norm_eq_abs]
  exact tsum_of_norm_bounded h₃.hasSum h₂

/-- An interval of natural numbers. -/
structure Iv where
  lo : ℕ
  hi : ℕ

def Iv.has (I : Iv) (h : ℕ) (x : ℝ) : Prop := (I.lo:ℝ) ≤ x*2^h ∧ x*2^h ≤ I.hi

def Iv.sq (I : Iv) : Iv := ⟨(I.lo*I.lo) >>> 80,(I.hi*I.hi) >>> 80 + 1⟩

theorem shift_le (r q : ℕ) : ((r >>> q:ℕ):ℝ) ≤ (r:ℝ)/2^q := by
  rw [Nat.shiftRight_eq_div_pow,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self r (2^q)

theorem Iv.has.sq {I : Iv} {x : ℝ} (h : I.has 80 x) (hx : 0 ≤ x) : I.sq.has 80 (x*x) := by
  obtain ⟨h₁,h₂⟩ := h
  have hp : (0:ℝ) < 2^80 := by positivity
  have he : x*x*2^80 = (x*2^80)*(x*2^80)/2^80 := by field_simp
  have h₀ : 0 ≤ x*2^80 := by positivity
  constructor
  · refine (shift_le _ _).trans ?_
    rw [he]
    refine div_le_div_of_nonneg_right ?_ hp.le
    push_cast
    exact mul_le_mul h₁ h₁ (Nat.cast_nonneg _) h₀
  · unfold Iv.sq
    push_cast
    refine le_trans ?_ (shift_nat _ _)
    rw [he]
    refine div_le_div_of_nonneg_right ?_ hp.le
    push_cast
    exact mul_le_mul h₂ h₂ h₀ (Nat.cast_nonneg _)

theorem Iv.has.drop {I : Iv} {x : ℝ} (h : I.has 80 x) :
    (Iv.mk (I.lo >>> 20) (I.hi >>> 20 + 1)).has 60 x := by
  obtain ⟨h₁,h₂⟩ := h
  have hp : (0:ℝ) < 2^20 := by positivity
  have he : x*2^60 = x*2^80/2^20 := by
    rw [eq_div_iff hp.ne',mul_assoc,←pow_add]
  constructor
  · refine (shift_le _ _).trans ?_
    rw [he]
    exact div_le_div_of_nonneg_right h₁ hp.le
  · push_cast
    refine le_trans ?_ (shift_nat _ _)
    rw [he]
    exact div_le_div_of_nonneg_right h₂ hp.le

def poly (a : ℤ) : ℤ :=
  ((((((((((((((((a+295147905179352825856)*a+81667768061025231231209905783624370749440)*a+21091061830899247366488252461977759158103914293399155963330560)*a+5057798457885971416101580625179487815030832930195179837243507269465645502672404480)*a+1119598964748304228788174577505832436390153602438463115895441329156094691465180550700035807488675676160)*a+227182511246923432462989998247804042732776557496078853780189552178463812761227757054867919801765251205137223401391427420160)*a+41907776429946383852536692385683410239948512117965109792486049308277627818327052103972193125633894157676221165765452780820564646862012389785600)*a+6957558238513124578755593733628980543117788544636491823738906146677787835663316879526865727805892459651427027799158243131348598862562814962091434848398749361766400)*a+1026754369630248382779371771227853507340210427723538288234093908534691835333770768488264914659668343337040322400912107201226139051347235576595384821853009917329735357060540141876019200)*a+132581925581925195451315908850303859015458561237685422802894876662094740931948922789222472528945486502818031601549120357074209590916960932779738533235239830537401336900742783842492756821546402065049190400)*a+14674229100056276368019850386751288047962077810863015450610208590947996971587655783045139865577695041114333393804301938652243395070886237014510130524657628242083199877208594425095035407914425016353666320013339336206870118400)*a+1353458743438596815148596492280110880429289000054075615479334422629885431393303864695026174766563935566219985687416717045361436422499501352512808646399945813455137122368346703375535233080426651444439108602951795230010368630189801230064156672000)*a+99867628218145249111500938900791462242284331028877603292226531019929090033619753502763775722913506425798545132967321686774570207657839811750347665993724009030506273990800409447919175218629670177364389615731099370746909551732215173856163885393880860825179127808000)*a+5526697736965498986266881868495694289528306857302201252959032282442301525343670118104779178089491137446604720308719040053217190329832133633814712130567120981246895607184117488553062341913614198420021746055438942455385611809360139822787853749826755229011233779096531276828910813184000)*a+203899157453104617481627048491632283796896919715682839482435721534704987529830619026566822768136578052831468415043204350664426848116545619184054913606682844652617638760369191949525279750462298158333463190937501035642101857564685667921886565266505194101891936515495401271629127131232118562893162610688000)*a+3761275574382428354650024768710651743792410239003088089540116553122028562350517806207293731373145710477687673119181635684093693929268133857712461574110370583168816372560837263099228966304907170241989228080309347216668524605135182529517731765014246328876327869151098158278120434975072478395917918918338511617988449271808000)

/-- Enclosure of `exp (a/2^64)` at scale `2^80`. -/
def start (a : ℤ) : Iv :=
  let n := poly a / 3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000
  ⟨(n-16).toNat,(n+17).toNat⟩

theorem poly_eq (a : ℤ) : (poly a:ℝ) =
    (3761275574382428354650024768710651743792410239003088089540116553122028562350517806207293731373145710477687673119181635684093693929268133857712461574110370583168816372560837263099228966304907170241989228080309347216668524605135182529517731765014246328876327869151098158278120434975072478395917918918338511617988449271808000:ℝ) * ∑ m ∈ range 17, ((a:ℝ)/2^64)^m/m.factorial := by
  unfold poly
  simp only [sum_range_succ,sum_range_zero,Nat.factorial]
  push_cast
  ring

theorem start_ok {a : ℤ} (ha : |(a:ℝ)| ≤ 2^62) : (start a).has 80 (Real.exp ((a:ℝ)/2^64)) := by
  set x := (a:ℝ)/2^64 with hx
  have hx' : |x| ≤ 1/4 := by
    rw [hx,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^64),div_le_iff₀ (by positivity)]
    exact ha.trans (by norm_num)
  have h := Real.exp_bound (hx'.trans (by norm_num)) (n:=17) (by norm_num)
  have h₁ : |x|^17 * ((Nat.succ 17:ℝ)/((Nat.factorial 17:ℝ)*(17:ℕ))) * 2^80 ≤ 16 := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx' 17)
      (by positivity : (0:ℝ) ≤ (Nat.succ 17:ℝ)/((Nat.factorial 17:ℝ)*(17:ℕ)))
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have h₂ : |Real.exp x*2^80 - (poly a:ℝ)/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000| ≤ 16 := by
    have he : Real.exp x*2^80 - (poly a:ℝ)/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000 =
        (Real.exp x - ∑ m ∈ range 17, x^m/m.factorial)*2^80 := by
      rw [poly_eq]
      ring
    rw [he,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^80)]
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans h₁
  have h₃ : ((poly a/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000:ℤ):ℝ) ≤ (poly a:ℝ)/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Int.ediv_mul_le (poly a) (by norm_num)
  have h₄ : (poly a:ℝ)/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000 ≤ ((poly a/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000:ℤ):ℝ)+1 := by
    rw [div_le_iff₀ (by norm_num)]
    have := (Int.lt_ediv_add_one_mul_self (poly a) (by norm_num : (0:ℤ) < 3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000)).le
    exact_mod_cast this
  obtain ⟨h₅,h₆⟩ := abs_le.mp h₂
  constructor
  · unfold start
    dsimp only
    rcases le_total 0 (poly a/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000-16) with h₀ | h₀
    · have : (((poly a/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000-16).toNat:ℕ):ℝ) = ((poly a/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000:ℤ):ℝ)-16 := by
        have := Int.toNat_of_nonneg h₀
        have hh : (((poly a/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000-16).toNat:ℤ):ℝ) = ((poly a/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000-16:ℤ):ℝ) := by rw [this]
        rw [Int.cast_natCast,Int.cast_sub] at hh
        rw [hh]
        norm_num
      rw [this]
      linarith
    · rw [Int.toNat_of_nonpos h₀]
      simp only [Nat.cast_zero]
      positivity
  · unfold start
    dsimp only
    have h₇ := Int.self_le_toNat (poly a/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000+17)
    have h₈ : ((poly a/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000:ℤ):ℝ)+17 ≤ (((poly a/3111254233598398093896897102228275814771986689997601920813533348613052177884378342080182232179818390698722357407275457010870770997872095019287947290141034616891748638311297484581379390723606844456992541365623489923738126488718958555936989826454241853361388191459585590692583116626466652876177408000+17).toNat:ℕ):ℝ) := by exact_mod_cast h₇
    linarith

def expI (a : ℤ) : Iv :=
  let I := (start a).sq.sq.sq.sq.sq.sq.sq.sq
  ⟨I.lo >>> 20,I.hi >>> 20 + 1⟩

theorem expI_ok {a : ℤ} (ha : |(a:ℝ)| ≤ 2^62) : (expI a).has 60 (Real.exp ((a:ℝ)/2^56)) := by
  have hs : ∀ {I : Iv} {y : ℝ}, I.has 80 (Real.exp y) → I.sq.has 80 (Real.exp (y+y)) := by
    intro I y h
    rw [Real.exp_add]
    exact h.sq (Real.exp_pos _).le
  have h := (hs (hs (hs (hs (hs (hs (hs (hs (start_ok ha)))))))))
  have he : ∀ y : ℝ, y/2^64+y/2^64+(y/2^64+y/2^64)+(y/2^64+y/2^64+(y/2^64+y/2^64))+
      (y/2^64+y/2^64+(y/2^64+y/2^64)+(y/2^64+y/2^64+(y/2^64+y/2^64))) = y/2^60 := by
    intro y; ring
  have he' : ∀ y : ℝ, y/2^60+y/2^60+(y/2^60+y/2^60)+(y/2^60+y/2^60+(y/2^60+y/2^60))+
      (y/2^60+y/2^60+(y/2^60+y/2^60)+(y/2^60+y/2^60+(y/2^60+y/2^60))) = y/2^56 := by
    intro y; ring
  simp only [he,he'] at h
  exact h.drop

theorem exp_nat {x : ℝ} {n : ℕ} (h : x ≤ n) : Real.exp x ≤ 2^(2*n) := by
  have h₁ : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  calc
    Real.exp x ≤ Real.exp ((n:ℝ)*1) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 1^n := Real.exp_nat_mul 1 n
    _ ≤ 4^n := pow_le_pow_left₀ (Real.exp_pos _).le h₁ n
    _ = 2^(2*n) := by rw [pow_mul]; norm_num

/-- Upper bound of `exp (a/2^56)` at scale `2^56` for small arguments. -/
theorem exp_small {x : ℝ} (h : x ≤ -56) : Real.exp x * 2^56 ≤ 1 := by
  have h₁ : Real.exp x ≤ Real.exp (-56) := Real.exp_le_exp.mpr h
  have h₂ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h₃ : (2:ℝ)^56 ≤ Real.exp 56 := by
    have := pow_le_pow_left₀ (by norm_num) h₂ 56
    rwa [←Real.exp_nat_mul,show ((56:ℕ):ℝ)*1 = 56 by norm_num] at this
  have h₄ : Real.exp (-56)*Real.exp 56 = 1 := by rw [←Real.exp_add]; norm_num
  calc
    _ ≤ Real.exp (-56) * 2^56 := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ Real.exp (-56) * Real.exp 56 := mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le
    _ = 1 := h₄

/-- `exp u - 1 - u - u^2/2` in units of `2^-56`, for `|u| ≤ d/2^56`. -/
def cube (d : ℕ) : ℕ := (d*d*d*(expI d).hi) / (6*2^172) + 1

theorem cube_ok {u : ℝ} {d : ℕ} (hd : d ≤ 2^62) (hu : |u*2^56| ≤ (d:ℝ)) :
    |(Real.exp u - (1+u+u*u/2))*2^56| ≤ (cube d:ℝ) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have hv : |u| ≤ (d:ℝ)/2^56 := by
    rw [le_div_iff₀ hp]
    rwa [abs_mul,abs_of_pos hp] at hu
  have h := taylor_exp 3 u
  have hs : ∑ m ∈ range 3, u^m/(m.factorial:ℝ) = 1+u+u*u/2 := by
    norm_num [sum_range_succ,Nat.factorial]
    ring
  rw [hs] at h
  have hE : Real.exp |u| ≤ ((expI d).hi:ℝ)/2^60 := by
    have h₀ : |((d:ℤ):ℝ)| ≤ 2^62 := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hd
    have h₁ := (expI_ok h₀).2
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv) (by positivity)) ?_
    simpa using h₁
  have h₁ : |u|^3/(Nat.factorial 3:ℝ)*Real.exp |u| ≤
      ((d:ℝ)/2^56)^3/6*(((expI d).hi:ℝ)/2^60) := by
    refine mul_le_mul ?_ hE (Real.exp_pos _).le (by positivity)
    rw [show ((Nat.factorial 3:ℕ):ℝ) = 6 by norm_num [Nat.factorial]]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hv 3) (by norm_num)
  rw [abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_right (h.trans h₁) hp.le).trans ?_
  have h₂ : ((d:ℝ)/2^56)^3/6*(((expI d).hi:ℝ)/2^60)*2^56 =
      ((d*d*d*(expI d).hi:ℕ):ℝ)/((6*2^172:ℕ):ℝ) := by
    push_cast
    ring
  rw [h₂]
  unfold cube
  push_cast
  rw [div_le_iff₀ (by positivity)]
  have h₃ := Nat.lt_div_mul_add (a:=d*d*d*(expI d).hi) (b:=6*2^172) (by positivity)
  have h₄ : ((d*d*d*(expI d).hi:ℕ):ℝ) <
      ((d*d*d*(expI d).hi/(6*2^172):ℕ):ℝ)*((6*2^172:ℕ):ℝ)+((6*2^172:ℕ):ℝ) := by exact_mod_cast h₃
  push_cast at h₄ ⊢
  linarith

variable {S : Shape} {M : Marks S.L} {x y : ℝ} {P R : Q}

/-- Drop the constant term. -/
def Q.vary (P : Q) : Q := ⟨0,P.b,P.c,P.w,P.z,P.r⟩

theorem Mem.vary {e : ℕ} (h : Mem S M e x P) : Mem S M e (x-P.a/2^e) P.vary := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  refine ⟨f,g,h₀,h₁,h₂,h₃,h₄,?_⟩
  have he : (x-(P.a:ℝ)/2^e)*2^e - (((0:ℤ):ℝ) + pair S.L M.μ f + pair S.L M.ν g) =
      x*2^e - (P.a + pair S.L M.μ f + pair S.L M.ν g) := by
    rw [sub_mul,div_mul_cancel₀ _ (by positivity : (2:ℝ)^e ≠ 0)]
    push_cast
    ring
  change |(x-(P.a:ℝ)/2^e)*2^e - (((0:ℤ):ℝ) + pair S.L M.μ f + pair S.L M.ν g)| ≤ _
  rw [he]
  exact h₅

def one : Q := ⟨2^56,0,0,0,0,0⟩
theorem one_ok (S : Shape) (M : Marks S.L) : Mem S M 56 1 one :=
  Mem.const S M 56 (by norm_num)

/-- The part of the exponential without the constant term. -/
def Shape.jet (S : Shape) (P : Q) : Q :=
  let u := P.vary
  ((one.add u).add (S.scale 1 1 (S.mul u u))).pad (cube P.dev)

theorem Mem.jet (hS : S.Fits) (hs : S.s = 56) (h : Mem S M 56 x P) (hd : P.dev ≤ 2^62) :
    Mem S M 56 (Real.exp (x-P.a/2^56)) (S.jet P) := by
  have hv := h.vary
  have hm : Mem S M 56 ((x-P.a/2^56)*(x-P.a/2^56)) (S.mul P.vary P.vary) := by
    have := Mem.mul hS (hs ▸ hv) (hs ▸ hv)
    rwa [hs] at this
  have hq : 1 ≤ S.F.k := by
    have := hS.room
    omega
  have h₁ := ((one_ok S M).add hv).add (hm.scale hS hq 1)
  refine h₁.weaken ?_
  have h₂ : |(x-P.a/2^56)*2^56| ≤ (P.dev:ℝ) := by
    have := h.dev
    rwa [sub_mul,div_mul_cancel₀ _ (by positivity : (2:ℝ)^56 ≠ 0)]
  have h₃ := cube_ok hd h₂
  refine le_of_eq_of_le (congrArg abs ?_) h₃
  push_cast
  ring

/-- The exponential. Very small values become a pure remainder. -/
def Shape.gexpAt (S : Shape) (P : Q) : Q :=
  bif decide (P.a+P.dev ≤ -4035225266123964416) then ⟨0,0,0,0,0,1⟩
  else bif decide (P.a ≤ 4611686018427387904) && (decide (-4611686018427387904 ≤ P.a) &&
      Nat.ble P.dev 4611686018427387904) then
    let H := S.jet P
    let I := expI P.a
    (S.scale I.hi 60 H).pad ((H.mag*(I.hi-I.lo)) >>> 60 + 1)
  else ⟨0,0,0,0,0,2^(2*((P.a+P.dev)/2^56+1).toNat+56)⟩

theorem Mem.gexpAt (hS : S.Fits) (hs : S.s = 56) (h : Mem S M 56 x P) :
    Mem S M 56 (Real.exp x) (S.gexpAt P) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have hd := (abs_le.mp h.dev).2
  have hx : x*2^56 ≤ ((P.a+P.dev:ℤ):ℝ) := by push_cast; linarith
  unfold Shape.gexpAt
  cases h₁ : decide (P.a+P.dev ≤ -4035225266123964416)
  · cases h₂ : (decide (P.a ≤ 4611686018427387904) && (decide (-4611686018427387904 ≤ P.a) &&
        Nat.ble P.dev 4611686018427387904))
    · refine Mem.bound S M 56 ?_
      rw [abs_of_pos (by positivity)]
      have h₃ : x ≤ ((((P.a+P.dev)/2^56+1).toNat:ℕ):ℝ) := by
        have h₄ := Int.self_le_toNat ((P.a+P.dev)/2^56+1)
        have h₅ : (((P.a+P.dev)/2^56+1:ℤ):ℝ) ≤ ((((P.a+P.dev)/2^56+1).toNat:ℕ):ℝ) := by
          exact_mod_cast h₄
        have h₆ := (Int.lt_ediv_add_one_mul_self (P.a+P.dev) (by norm_num : (0:ℤ) < 2^56)).le
        have h₇ : ((P.a+P.dev:ℤ):ℝ) ≤ (((P.a+P.dev)/2^56+1:ℤ):ℝ)*2^56 := by exact_mod_cast h₆
        exact (le_of_mul_le_mul_right (hx.trans h₇) hp).trans h₅
      have h₄ := mul_le_mul_of_nonneg_right (exp_nat h₃) hp.le
      refine h₄.trans (le_of_eq ?_)
      push_cast
      rw [pow_add]
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h₂
    obtain ⟨h₃,h₄,h₅⟩ := h₂
    have hd' : P.dev ≤ 2^62 := by simpa using Nat.le_of_ble_eq_true h₅
    have ha : |(P.a:ℝ)| ≤ 2^62 := by
      rw [abs_le]
      constructor
      · have : ((-4611686018427387904:ℤ):ℝ) ≤ P.a := by exact_mod_cast h₄
        push_cast at this
        linarith
      · have : (P.a:ℝ) ≤ ((4611686018427387904:ℤ):ℝ) := by exact_mod_cast h₃
        push_cast at this
        linarith
    obtain ⟨e₁,e₂⟩ := expI_ok ha
    have hH := h.jet hS hs hd'
    have hq : 60 ≤ S.F.k := by
      have := hS.wide
      omega
    refine (hH.scale hS hq ((expI P.a).hi:ℤ)).weaken ?_
    have hm := hH.mag
    set H := S.jet P with hHdef
    set I := expI P.a with hI
    set v := Real.exp (x-P.a/2^56) with hv
    have h₆ : Real.exp x = v*Real.exp ((P.a:ℝ)/2^56) := by
      rw [hv,←Real.exp_add]
      congr 1
      ring
    have h₇ : (I.lo:ℝ) ≤ I.hi := e₁.trans e₂
    have h₈ : I.lo ≤ I.hi := by exact_mod_cast h₇
    have h₉ : Real.exp x*2^56 - v*(((I.hi:ℤ):ℝ)/2^60)*2^56 =
        (v*2^56)*((Real.exp ((P.a:ℝ)/2^56)*2^60-I.hi)/2^60) := by
      rw [h₆]
      push_cast
      field_simp
    rw [h₉,abs_mul,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^60)]
    have h₁₀ : |Real.exp ((P.a:ℝ)/2^56)*2^60-I.hi| ≤ ((I.hi-I.lo:ℕ):ℝ) := by
      rw [Nat.cast_sub h₈,abs_le]
      constructor <;> linarith
    calc
      _ ≤ (H.mag:ℝ)*(((I.hi-I.lo:ℕ):ℝ)/2^60) :=
        mul_le_mul hm (div_le_div_of_nonneg_right h₁₀ (by positivity)) (by positivity)
          (Nat.cast_nonneg _)
      _ = ((H.mag*(I.hi-I.lo):ℕ):ℝ)/2^60 := by push_cast; ring
      _ ≤ _ := by
        refine (shift_nat _ _).trans ?_
        push_cast
        exact le_rfl
  · refine Mem.bound S M 56 ?_
    rw [abs_of_pos (by positivity)]
    have h₂ : P.a+P.dev ≤ -4035225266123964416 := by simpa using h₁
    have h₃ : ((P.a+P.dev:ℤ):ℝ) ≤ -4035225266123964416 := by exact_mod_cast h₂
    have h₄ : x ≤ -56 := by
      refine le_of_mul_le_mul_right (hx.trans (h₃.trans (le_of_eq ?_))) hp
      norm_num
    exact_mod_cast exp_small h₄

/-- The exponential after a recount of the norms. -/
def Shape.gexp (S : Shape) (P : Q) : Q := S.gexpAt (S.tidy P)
theorem Mem.gexp (hS : S.Fits) (hs : S.s = 56) (h : Mem S M 56 x P) :
    Mem S M 56 (Real.exp x) (S.gexp P) := (h.tidy hS).gexpAt hS hs

/-- One over a positive value. -/
def Shape.first (P : Q) : ℕ := 2^112 / P.a.toNat
def Shape.delta (S : Shape) (P : Q) : Q := (S.scale (Shape.first P) 56 P).sub one
def Shape.invOK (S : Shape) (P : Q) : Bool :=
  Nat.blt 0 (Shape.first P) && Nat.blt (S.delta P).mag (2^56)
def Shape.inv (S : Shape) (P : Q) : Q :=
  let D := S.delta P
  let m := D.mag
  S.scale (Shape.first P) 56 (((one.sub D).add (S.mul D D)).pad (m*m*m/(2^56*(2^56-m))+1))

theorem Mem.inv (hS : S.Fits) (hs : S.s = 56) (h : Mem S M 56 y P) (hk : S.invOK P = true) :
    y ≠ 0 ∧ Mem S M 56 (1/y) (S.inv P) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have hq : 56 ≤ S.F.k := hs ▸ hS.room
  unfold Shape.invOK at hk
  rw [Bool.and_eq_true] at hk
  have h₁ : 0 < Shape.first P := Nat.blt_eq.mp hk.1
  have h₂ : (S.delta P).mag < 2^56 := Nat.blt_eq.mp hk.2
  set v : ℝ := ((Shape.first P:ℤ):ℝ)/2^56 with hv
  have hv₀ : 0 < v := by
    rw [hv]
    have : (0:ℝ) < ((Shape.first P:ℤ):ℝ) := by exact_mod_cast h₁
    positivity
  have hD : Mem S M 56 (y*v-1) (S.delta P) :=
    (h.scale hS hq (Shape.first P:ℤ)).sub (one_ok S M)
  set δ := y*v-1 with hδ
  set m := (S.delta P).mag with hm
  have hδm : |δ| ≤ (m:ℝ)/2^56 := by
    have := hD.mag
    rw [abs_mul,abs_of_pos hp] at this
    rwa [le_div_iff₀ hp]
  have hm₁ : (m:ℝ) < 2^56 := by exact_mod_cast h₂
  have hm₂ : (m:ℝ)/2^56 < 1 := by rwa [div_lt_one hp]
  have hδ₁ := abs_lt.mp (lt_of_le_of_lt hδm hm₂)
  have hs₁ : 0 < 1+δ := by linarith
  have hy : y ≠ 0 := by
    rintro rfl
    rw [hδ] at hs₁
    simp at hs₁
  refine ⟨hy,?_⟩
  have hDD : Mem S M 56 (δ*δ) (S.mul (S.delta P) (S.delta P)) := by
    have := Mem.mul hS (hs ▸ hD) (hs ▸ hD)
    rwa [hs] at this
  have h₃ : Mem S M 56 (1/(1+δ)) (((one.sub (S.delta P)).add
      (S.mul (S.delta P) (S.delta P))).pad (m*m*m/(2^56*(2^56-m))+1)) := by
    refine (((one_ok S M).sub hD).add hDD).weaken ?_
    have h₄ : 1/(1+δ)*2^56-(1-δ+δ*δ)*2^56 = -(δ*δ*δ)/(1+δ)*2^56 := by
      field_simp
      ring
    rw [h₄,abs_mul,abs_div,abs_neg,abs_mul,abs_mul,abs_of_pos hs₁,abs_of_pos hp]
    have h₅ : (0:ℝ) < 1-(m:ℝ)/2^56 := by linarith
    have h₆ : 1-(m:ℝ)/2^56 ≤ 1+δ := by linarith [(abs_le.mp hδm).1]
    have h₇ : |δ| * |δ| * |δ| ≤ (m:ℝ)/2^56*((m:ℝ)/2^56)*((m:ℝ)/2^56) := by
      have a₁ := mul_le_mul hδm hδm (abs_nonneg _) (by positivity)
      exact mul_le_mul a₁ hδm (abs_nonneg _) (by positivity)
    have h₈ : |δ| * |δ| * |δ|/(1+δ)*2^56 ≤
        (m:ℝ)/2^56*((m:ℝ)/2^56)*((m:ℝ)/2^56)/(1-(m:ℝ)/2^56)*2^56 :=
      mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) h₇ h₅ h₆) hp.le
    refine h₈.trans ?_
    have h₉ : (m:ℝ)/2^56*((m:ℝ)/2^56)*((m:ℝ)/2^56)/(1-(m:ℝ)/2^56)*2^56 =
        ((m*m*m:ℕ):ℝ)/((2^56*(2^56-m):ℕ):ℝ) := by
      have hc : ((2^56-m:ℕ):ℝ) = 2^56-(m:ℝ) := by
        rw [Nat.cast_sub h₂.le]
        norm_num
      have hn : (2:ℝ)^56-m ≠ 0 := by linarith
      have gen : ∀ X a : ℝ, X ≠ 0 → X-a ≠ 0 → a/X*(a/X)*(a/X)/(1-a/X)*X = a*a*a/(X*(X-a)) := by
        intro X a hX ha
        have : 1-a/X = (X-a)/X := by field_simp
        rw [this]
        field_simp
      rw [gen _ _ hp.ne' hn,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,hc,Nat.cast_pow,Nat.cast_ofNat]
    have hb : 0 < 2^56*(2^56-m) := by
      have : 0 < 2^56-m := Nat.sub_pos_of_lt h₂
      positivity
    rw [h₉,div_le_iff₀ (by exact_mod_cast hb)]
    have h₁₀ := (Nat.lt_div_mul_add (a:=m*m*m) (b:=2^56*(2^56-m)) hb).le
    have h₁₁ : ((m*m*m:ℕ):ℝ) ≤ ((m*m*m/(2^56*(2^56-m)):ℕ):ℝ)*((2^56*(2^56-m):ℕ):ℝ)+
        ((2^56*(2^56-m):ℕ):ℝ) := by exact_mod_cast h₁₀
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact h₁₁
  have h₁₂ := h₃.scale hS hq (Shape.first P:ℤ)
  have h₁₃ : 1/(1+δ)*(((Shape.first P:ℤ):ℝ)/2^56) = 1/y := by
    rw [←hv,show 1+δ = y*v by rw [hδ]; ring,one_div,one_div,mul_inv,mul_assoc,
      inv_mul_cancel₀ hv₀.ne',mul_one]
  rwa [h₁₃] at h₁₂

/-- `1/(1+exp(-t))` at scale `2^56` with its error. -/
def sig (t : ℤ) : ℤ × ℕ :=
  let I : Iv := bif Nat.ble 4035225266123964416 t.natAbs then ⟨0,16⟩ else expI (-(t.natAbs:ℤ))
  let q : ℕ := (I.hi*2^56)/(2^60+I.hi)
  (bif decide (t < 0) then (q:ℤ) else 2^56-q, (I.hi-I.lo) >>> 4 + 4)

/-- Multiplication by a real number within `2^-q` of `k/2^q`. -/
def Shape.near (S : Shape) (k : ℤ) (q : ℕ) (P : Q) : Q := (S.scale k q P).pad (P.mag >>> q + 1)

theorem Mem.near {e q : ℕ} {c : ℝ} (hS : S.Fits) (hq : q ≤ S.F.k) (h : Mem S M e x P) {k : ℤ}
    (hc : |c*2^q-k| ≤ 1) : Mem S M e (x*c) (S.near k q P) := by
  refine (h.scale hS hq k).weaken ?_
  have hp : (0:ℝ) < 2^q := by positivity
  have he : x*c*2^e - x*((k:ℝ)/2^q)*2^e = (x*2^e)*((c*2^q-k)/2^q) := by
    field_simp
  rw [he,abs_mul,abs_div,abs_of_pos hp]
  have h₁ : |x*2^e| * (|c*2^q-k|/2^q) ≤ (P.mag:ℝ)*(1/2^q) :=
    mul_le_mul h.mag (div_le_div_of_nonneg_right hc hp.le) (by positivity) (Nat.cast_nonneg _)
  refine h₁.trans ?_
  rw [mul_one_div]
  refine (shift_nat _ _).trans ?_
  push_cast
  exact le_rfl

/-- `-x^2/2`. -/
def Shape.sq (S : Shape) (P : Q) : Q := (S.scale 1 1 (S.mul P P)).neg
theorem Mem.sq (hS : S.Fits) (hs : S.s = 56) (h : Mem S M 56 x P) :
    Mem S M 56 (-(x^2/2)) (S.sq P) := by
  have hq : 1 ≤ S.F.k := by
    have := hS.wide
    omega
  have h₁ : Mem S M 56 (x*x) (S.mul P P) := by
    have := Mem.mul hS (hs ▸ h) (hs ▸ h)
    rwa [hs] at this
  have h₂ := (h₁.scale hS hq 1).neg
  have h₃ : -(x*x*(((1:ℤ):ℝ)/2^1)) = -(x^2/2) := by push_cast; ring
  rwa [h₃] at h₂

/-! ### Evaluation order. `force` replaces a term by its value and changes nothing else. -/
def seqN {α : Sort*} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m+1 => k (m+1)
def seqZ {α : Sort*} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | .ofNat n => seqN n fun n => k (.ofNat n)
  | .negSucc n => seqN n fun n => k (.negSucc n)
theorem seqN_eq {α : Sort*} (n : ℕ) (k : ℕ → α) : seqN n k = k n := by cases n <;> rfl
theorem seqZ_eq {α : Sort*} (z : ℤ) (k : ℤ → α) : seqZ z k = k z := by
  cases z with
  | ofNat n => exact seqN_eq n fun n => k (.ofNat n)
  | negSucc n => exact seqN_eq n fun n => k (.negSucc n)
def Q.force {α : Sort*} (P : Q) (k : Q → α) : α :=
  seqZ P.a fun a => seqZ P.b fun b => seqZ P.c fun c =>
    seqN P.w fun w => seqN P.z fun z => seqN P.r fun r => k ⟨a,b,c,w,z,r⟩
theorem Q.force_eq {α : Sort*} (P : Q) (k : Q → α) : P.force k = k P := by
  unfold Q.force
  rw [seqZ_eq,seqZ_eq,seqZ_eq,seqN_eq,seqN_eq,seqN_eq]
def forceL {α : Sort*} : List Q → (List Q → α) → α
  | [],k => k []
  | P::l,k => P.force fun P => forceL l fun l => k (P::l)
theorem forceL_eq {α : Sort*} (l : List Q) (k : List Q → α) : forceL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons P l ih => rw [forceL,Q.force_eq,ih]
end W19

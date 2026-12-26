/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PanStatements

@[expose] public section

/-! Lane E, layer 7 (`WeightLayer`), part 1: a test over the integers for the weights of the force on an interval of phases `x = (p+t)/q`,
`|t| ≤ R`. Everything is a polynomial in `t`; the velocity in a cell is bounded without the nodes, the mass by its 48 summands. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace PanPlan.Weight
open Wits.Gaussian.V14

abbrev S : ℤ := 1000000000000000
def addL : List ℤ → List ℤ → List ℤ
  | [],b => b
  | a::l,[] => a::l
  | a::l,b::m => (a+b)::addL l m
def smul (c : ℤ) (l : List ℤ) : List ℤ := l.map (c*·)
/-- `2 (p+t) u - q² v` -/
def step (p q : ℤ) (u v : List ℤ) : List ℤ := addL (addL (smul (2*p) u) (0::smul 2 u)) (smul (-(q*q)) v)
/-- the pairs `q^20 T_k`, `q^20 T_k'` as polynomials in `t`, `k` from the current index to 20 -/
def tabs (p q : ℤ) : ℕ → List ℤ → List ℤ → List ℤ → List ℤ → List (List ℤ × List ℤ)
  | 0,_,_,_,_ => []
  | n+1,u,u',w,w' => (smul (q^n) u,smul (q^n) w)::tabs p q n u' (step p q u' u) w' (addL (step p q w' w) (smul (2*q) u'))
def table (p q : ℤ) : List (List ℤ × List ℤ) := tabs p q 21 [1] [p,1] [] [q]
def comb : List ℤ → List (List ℤ) → List ℤ
  | a::l,u::T => addL (smul a u) (comb l T)
  | _,_ => []
def rad (R : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::l => |a|+R*rad R l
/-- centre and radius in units of `1/S` of the polynomial times `N/M` -/
def app (R N M : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0,0)
  | a::l => (a*N*S/M,R*rad R l*N*S/M+2)
def lo (a : ℤ × ℤ) : ℤ := a.1-a.2
def hi (a : ℤ × ℤ) : ℤ := a.1+a.2
def mag (a : ℤ × ℤ) : ℤ := |a.1|+a.2
def sumD : List (ℤ × ℤ) → ℤ
  | [] => 0
  | a::l => mag a+sumD l
def sumE : ℤ → List (ℤ × ℤ) → ℤ
  | _,[] => 0
  | k,a::l => k*k*mag a+sumE (k+1) l
/-- bound for the velocity in a cell -/
def ellB (w v₀ v₁ : ℤ × ℤ) : List (ℤ × ℤ) → List (ℤ × ℤ) → ℤ
  | d₀::d₁::d,_::e₁::e =>
    let ap := 2*max (hi v₀) (hi v₁)*S/lo w+1
    let am := 2*min (lo v₀) (lo v₁)*S/hi w
    if 0 ≤ lo e₁ ∧ 0 ≤ am ∧ 0 ≤ max (hi v₀) (hi v₁) ∧ ap*hi e₁ ≤ lo d₀*S then hi d₀-am*lo e₁/S+mag d₁+sumD d+ap*sumE 2 e/S+1 else 1650000000000000
  | _,_ => 1650000000000000
/-- lower bound for `S exp (u/S)` by twelve terms -/
def series (u : ℤ) : ℕ → ℤ → ℤ → ℤ → ℤ
  | 0,_,_,a => a
  | n+1,k,t,a => let s := t*u/(k*S); series u n (k+1) s (a+s)
def expl (u : ℤ) : ℤ :=
  let a := series (u/16) 12 1 S S
  let a := a*a/S
  let a := a*a/S
  let a := a*a/S
  a*a/S
/-- nodes (rounded down) and weights (rounded up) of the rule -/
def rl : List (ℤ × ℤ) := [(-998771007252427,3153346052306),(-993530172266351,7327553901277),(-984124583722827,11477234579235),(-970591592546248,15579315722944),(-952987703160431,19616160457356),(-931386690706555,23570760839325),(-905879136715570,27426509708357),(-876572020274248,31167227832799),(-843588261624394,34777222564771),(-807066204029443,38241351065831),(-767159032515741,41545082943465),(-724034130923815,44674560856695),(-677872379632664,47616658492491),(-628867396776514,50359035553855),(-577224726083973,52890189485194),(-523160974722234,55199503699985),(-466902904750959,57277292100404),(-408686481990717,59114839698396),(-348755886292161,60704439165894),(-287362487355456,62039423159893),(-224763790394690,63114192286255),(-161222356068892,63924238584649),(-97004699209463,64466164435951),(-32380170962870,64737696812684),(32380170962869,64737696812684),(97004699209462,64466164435951),(161222356068891,63924238584649),(224763790394689,63114192286255),(287362487355455,62039423159893),(348755886292160,60704439165894),(408686481990716,59114839698396),(466902904750958,57277292100404),(523160974722233,55199503699985),(577224726083972,52890189485194),(628867396776513,50359035553855),(677872379632663,47616658492491),(724034130923814,44674560856695),(767159032515740,41545082943465),(807066204029442,38241351065831),(843588261624393,34777222564771),(876572020274247,31167227832799),(905879136715569,27426509708357),(931386690706554,23570760839325),(952987703160430,19616160457356),(970591592546247,15579315722944),(984124583722826,11477234579235),(993530172266350,7327553901277),(998771007252426,3153346052306)]
def place (z c₀ c₁ : ℤ) : ℤ := ((S-z)*c₀+(S+z)*c₁)/(2*S)
def massB (c₀ c₁ : ℤ × ℤ) (g : ℤ) : List (ℤ × ℤ) → ℤ
  | [] => 0
  | (z,co)::l => let y := max 0 (|place z c₀.1 c₁.1|-g); co*S/expl (y*y/(50*S))+1+massB c₀ c₁ g l
def KAP : ℤ := 398942280401434
def cellT (T : List (List ℤ × List ℤ)) (q R dn dd : ℤ) (c e : List ℤ) (P : List (List ℤ)) (tw : ℤ) : Bool :=
  let U := T.map Prod.fst
  let V := T.map Prod.snd
  let Z := 800000000000000000000*q^20
  let a := comb c U
  let b := comb e U
  let c₀ := app R 1 Z a
  let c₁ := app R 1 Z b
  let w := app R 1 Z (addL b (smul (-1) a))
  let L := ellB w (app R dn (Z*dd) (comb c V)) (app R dn (Z*dd) (comb e V)) (P.map fun l => app R dn (Z*dd) (comb l V)) (P.map fun l => app R 1 Z (comb l U))
  let M := hi w*KAP*massB c₀ c₁ (max c₀.2 c₁.2+|c₁.1-c₀.1|/(2*S)+3) rl/(10*S*S)+1
  decide (0 < lo w ∧ 0 ≤ L ∧ 2*L*M ≤ tw*S)
def cutT (T : List (List ℤ × List ℤ)) (q R dn dd : ℤ) (c : List ℤ) (tu : ℤ) : Bool :=
  let Z := 800000000000000000000*q^20
  let a := app R 1 Z (comb c (T.map Prod.fst))
  let y := max 0 (|a.1|-a.2)
  decide (KAP*mag (app R dn (Z*dd) (comb c (T.map Prod.snd))) ≤ 5*expl (y*y/(50*S))*tu)
def tWa : Fin 12 → ℤ := ![10^10,10^10,9*10^11,48*10^12,46*10^13,94*10^13,472*10^12,51*10^12,10^12,10^10,10^10,10^10]
def tUa : Fin 11 → ℤ := ![10^10,10^10,35*10^10,117*10^11,651*10^11,67*10^12,122*10^11,35*10^10,10^10,10^10,10^10]
def tWw : Fin 13 → ℤ := ![10^10,10^10,10^10,9*10^11,48*10^12,46*10^13,94*10^13,46*10^13,48*10^12,9*10^11,10^10,10^10,10^10]
def tUw : Fin 12 → ℤ := ![10^10,10^10,10^10,35*10^10,117*10^11,651*10^11,651*10^11,117*10^11,35*10^10,10^10,10^10,10^10]
def arcT (p : ℤ) : Prop := (∀ i : Fin 12, cellT (table p 8000) 8000 171 200000000000000000 329462462351828166 (Outer.Arc.cuts i.castSucc) (Outer.Arc.cuts i.succ) (Outer.Arc.cells i) (tWa i) = true) ∧
  ∀ i : Fin 11, cutT (table p 8000) 8000 171 200000000000000000 329462462351828166 (Outer.Arc.cuts i.castSucc.succ) (tUa i) = true
def wideT (p : ℤ) : Prop := (∀ i : Fin 13, cellT (table p 10) 10 1 25 4 (Outer.Wide13.cuts i.castSucc) (Outer.Wide13.cuts i.succ) (Outer.Wide13.cells i) (tWw i) = true) ∧
  ∀ i : Fin 12, cutT (table p 10) 10 1 25 4 (Outer.Wide13.cuts i.castSucc.succ) (tUw i) = true
instance (p : ℤ) : Decidable (arcT p) := by unfold arcT; infer_instance
instance (p : ℤ) : Decidable (wideT p) := by unfold wideT; infer_instance
set_option maxRecDepth 100000
theorem arc₀ : arcT 7203 := by decide +kernel
theorem arc₁ : arcT 7545 := by decide +kernel
theorem arc₂ : arcT 7887 := by decide +kernel
theorem arc₃ : arcT 8229 := by decide +kernel
theorem wide₀ : wideT (-1) := by decide +kernel
theorem wide₁ : wideT 1 := by decide +kernel
end PanPlan.Weight

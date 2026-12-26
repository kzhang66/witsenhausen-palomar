/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14InlineTransferZEnvPackets

@[expose] public section

/-! ### V14BridgeQuadLine -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
def S : ℤ := 10^24
theorem spos : 0 < (S:ℝ) := by norm_num [S]

structure Line where
  a : ℤ
  b : ℤ
  r : ℤ

def err (p q : Line) : ℤ :=
  |p.a| *q.r + |q.a| *p.r + (|p.b|+p.r)*(|q.b|+q.r)
def plus (p q : Line) : Line := ⟨p.a+q.a,p.b+q.b,p.r+q.r⟩
def neg (p : Line) : Line := ⟨-p.a,-p.b,p.r⟩
def times (p q : Line) : Line :=
  ⟨p.a*q.a/S,(p.a*q.b+p.b*q.a)/S,err p q/S+3⟩
def widen (p : Line) (e : ℤ) : Line := ⟨p.a,p.b,p.r+e⟩
def K (n : ℤ) : Line := ⟨n*10^12,0,0⟩
def Enc (p : Line) (t x : ℝ) : Prop :=
  |(S:ℝ)*x-((p.a:ℝ)+p.b*t)| ≤ (p.r:ℝ)
variable {p q : Line} {x y t : ℝ}

theorem Enc.plus (hp : Enc p t x) (hq : Enc q t y) : Enc (plus p q) t (x+y) := by
  simp only [Enc,CheckedQuad.plus,Int.cast_add]
  rw [show (S:ℝ)*(x+y)-((p.a+q.a:ℝ)+(p.b+q.b:ℝ)*t) =
    (S*x-(p.a+p.b*t))+(S*y-(q.a+q.b*t)) by ring]
  exact (abs_add_le ..).trans (add_le_add hp hq)
theorem Enc.neg (hp : Enc p t x) : Enc (neg p) t (-x) := by
  simp only [Enc,CheckedQuad.neg,Int.cast_neg]
  rw [show (S:ℝ)*(-x)-(-(p.a:ℝ)+ -p.b*t) = -(S*x-(p.a+p.b*t)) by ring,abs_neg]
  exact hp
theorem Enc.wider {e : ℤ} (hp : Enc p t x) (h : |y-x| ≤ e/(S:ℝ)) :
    Enc (widen p e) t y := by
  simp only [Enc,widen,Int.cast_add]
  have he : |(S:ℝ)*y-S*x| ≤ e := by
    rw [←mul_sub,abs_mul,abs_of_pos spos,mul_comm]
    exact (le_div_iff₀ spos).mp h
  rw [add_comm (p.r:ℝ)]
  exact (abs_sub_le _ ((S:ℝ)*x) _).trans (add_le_add he hp)
theorem const_ok (n : ℤ) (t : ℝ) : Enc (K n) t ((n:ℝ)/10^12) := by
  unfold Enc K S
  push_cast
  ring_nf; simp

theorem div_round (a : ℤ) :
    0 ≤ (a:ℝ)-((a/S:ℤ):ℝ)*S ∧ (a:ℝ)-((a/S:ℤ):ℝ)*S ≤ S := by
  have hu : 0 ≤ a%S ∧ a%S ≤ S :=
    ⟨Int.emod_nonneg _ (by norm_num [S]),(Int.emod_lt_of_pos _ (by norm_num [S])).le⟩
  have he : a-a/S*S=a%S := by rw [Int.emod_def,mul_comm]
  exact_mod_cast (show 0 ≤ a-a/S*S ∧ a-a/S*S ≤ S by rwa [he])

theorem prod_remainder (hp : Enc p t x) (hq : Enc q t y) (ht : |t| ≤ 1) :
    |(S:ℝ)^2*(x*y)-((p.a:ℝ)*q.a+(p.a*q.b+p.b*q.a)*t)| ≤ (err p q:ℝ) := by
  let u := (S:ℝ)*x-((p.a:ℝ)+p.b*t)
  let v := (S:ℝ)*y-((q.a:ℝ)+q.b*t)
  have hu : |u| ≤ p.r := hp
  have hv : |v| ≤ q.r := hq
  have ha : |(p.b:ℝ)*t+u| ≤ |(p.b:ℝ)|+p.r :=
    (abs_add_le ..).trans (add_le_add (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) ht) hu)
  have hb : |(q.b:ℝ)*t+v| ≤ |(q.b:ℝ)|+q.r :=
    (abs_add_le ..).trans (add_le_add (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) ht) hv)
  rw [show (S:ℝ)^2*(x*y)-((p.a:ℝ)*q.a+(p.a*q.b+p.b*q.a)*t) =
    (p.a*v+q.a*u)+(p.b*t+u)*(q.b*t+v) by dsimp [u,v];ring]
  simp only [err,Int.cast_add,Int.cast_mul,Int.cast_abs]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul];exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  · rw [abs_mul];exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem rounded (a b r : ℤ) (ht : |t| ≤ 1)
    (h : |(S:ℝ)^2*x-((a:ℝ)+b*t)| ≤ (r:ℝ)) :
    Enc ⟨a/S,b/S,r/S+3⟩ t x := by
  simp only [Enc,Int.cast_add,Int.cast_ofNat]
  apply le_of_mul_le_mul_right _ spos
  rw [←abs_of_pos spos,←abs_mul,abs_of_pos spos]
  have ha := div_round a
  have hb := div_round b
  have hc := (div_round r).2
  let A := (a:ℝ)-((a/S:ℤ):ℝ)*S
  let B := (b:ℝ)-((b/S:ℤ):ℝ)*S
  rw [show ((S:ℝ)*x-(((a/S:ℤ):ℝ)+((b/S:ℤ):ℝ)*t))*S =
      (S^2*x-(a+b*t))+(A+B*t) by dsimp [A,B]; ring]
  have hd : |A+B*t| ≤ (S:ℝ)+S := by
    apply (abs_add_le ..).trans
    rw [abs_of_nonneg (show 0 ≤ A from ha.1),abs_mul,abs_of_nonneg (show 0 ≤ B from hb.1)]
    exact add_le_add ha.2 ((mul_le_of_le_one_right hb.1 ht).trans hb.2)
  apply (abs_add_le ..).trans
  exact (add_le_add h hd).trans (by linarith only [hc])

theorem Enc.times (hp : Enc p t x) (hq : Enc q t y) (ht : |t| ≤ 1) :
    Enc (times p q) t (x*y) := by
  apply rounded _ _ _ ht
  push_cast
  exact prod_remainder hp hq ht
end Wits.Gaussian.V14.CheckedQuad
end
end

/-! ### V14BridgeQuadRef -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
open InlineTransfer.Envelope InlineTransfer.Rebase

def signal (s : Bool) := if s then arc6 else arc5
def bias (s : Bool) : ℝ := if s then 44.609 else 35.9
def base (s : Bool) : ℤ := if s then 40 else 32
def which (s : Bool) : Fin 7 := if s then 6 else 5
def domain (s : Bool) : Set ℝ :=
  if s then Icc 40.36984 49.4 else Icc 31.972092 40.37349

def short (s : Bool) (t : ℝ) :=
  if s then -0.027759947997+t*(0.278618445061+t*(0.022889991007+t*(0.000507846651+t*(-0.000601352273))))
  else -0.021463651047+t*(0.291668975363+t*(0.021273278342+t*(0.000107778802+t*(-0.000536069855))))

def newDigits (s : Bool) : List ℤ :=
  let cs := if s then [356739676323233,2231994640394,89154554936,1015693302,-601352273]
    else [287111775695427,2333998475716,82948833948,215557604,-536069855]
  cs.map (fun z : ℤ => z * (10^58/8))

def loA (s : Bool) := (base s-10)*X
def hiA (s : Bool) := (base s+10)*X
def newMap (s : Bool) : Rebase.Map :=
  let i := which s
  ⟨1*(start i true+stop i true)-loA s-hiA s,1*(stop i true-start i true),hiA s-loA s⟩

theorem rebased (s : Bool) (x : ℝ) :
    point (newMap s) (argument0 (which s) true x) = (x-base s)/10 := by
  rw [newMap,rescale]
  cases s <;> norm_num [loA,hiA,base,X] <;> ring

theorem translated (s : Bool) (t : ℝ) :
    val t 0 (newDigits s)/(Y:ℝ) = short s t + bias s := by
  cases s <;> norm_num [val,Outer.evaluate,Outer.cheb,newDigits,short,bias,Y] <;> ring

def test (s : Bool) :=
  let i := which s
  decide ((Rebase.mass (residual (newMap s) (newDigits s) (refMap i true) (digits i)):ℤ) <
    10^63 * units (newMap s) (newDigits s) * units (refMap i true) (digits i))

set_option maxHeartbeats 75000000 in
theorem computed : ∀ s, test s = true := by decide +kernel

theorem inside {s : Bool} {x : ℝ} (hx : x ∈ domain s) : x ∈ support (which s) true := by
  have hd : ∀ s, start (which s) true ≤ (if s then 40369840 else 31972092)*10^27 ∧
      (if s then 49400000 else 40373490)*10^27 ≤ stop (which s) true := by decide +kernel
  have hh := hd s
  rw [support,mem_Icc,div_le_iff₀ X_pos,le_div_iff₀ X_pos]
  have h₁ := (Int.cast_le (R:=ℝ)).mpr hh.1
  have h₂ := (Int.cast_le (R:=ℝ)).mpr hh.2
  cases s <;> norm_num [domain,X,mem_Icc] at hx h₁ h₂ ⊢ <;>
    constructor <;> linarith only [hx.1,hx.2,h₁,h₂]

theorem approximate {s : Bool} {x : ℝ} (hx : x ∈ domain s) :
    |signal s x-short s ((x-base s)/10)| ≤ 1e-7 := by
  let i := which s
  have hm : 0 < (newMap s).d := by cases s <;> decide +kernel
  have hr := (ranges i true).1
  have hp := mul_pos (units_pos (newMap s) (newDigits s) hm)
    (units_pos (refMap i true) (digits i) hr)
  have he : signal s x = continued94 (ref i) x - bias s := by cases s <;> rfl
  have hd := max_error (refMap i true) (digits i) (ds:=newDigits s) hm hr
    (support_chart i true (inside hx))
  have hs : |val (point (newMap s) (argument0 i true x)) 0 (newDigits s) / (Y:ℝ) -
      continued94 (ref i) x| < ((10^63:ℤ):ℝ)/Y := by
    rw [←ref_at i true,←sub_div,abs_div,abs_of_pos Y_pos,div_lt_div_iff_of_pos_right Y_pos]
    apply (mul_lt_mul_iff_of_pos_right hp).mp
    apply hd.trans_lt
    rw [←mul_assoc]
    have ht := of_decide_eq_true (computed s)
    exact_mod_cast ht
  rw [rebased,translated] at hs
  rw [he,show continued94 (ref i) x-bias s-short s ((x-base s)/10) =
    -(short s ((x-base s)/10)+bias s-continued94 (ref i) x) by ring,abs_neg]
  exact hs.le.trans (by norm_num [Y])
end Wits.Gaussian.V14.CheckedQuad
end
end

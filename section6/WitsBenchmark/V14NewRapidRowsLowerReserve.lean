/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRowsLowerTransfer_T

@[expose] public section

/- Reserve -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows70Support
open Parameters Local Local.Low TableBound Trace Packet Central Saving
open Saving.Hard.Price.Acc Saving.Hard.Price.Acc.Rows60Binary
set_option maxHeartbeats 35000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {i j l r w g : ℕ} {V W d a x : ℝ}

def Credit (V : ℝ) (j : ℕ) : Prop :=
  ∃ t > 0, max 0 (min 0.225 (0.47 - 0.1 * step j)) - 0.0000001 ≤
    ((step j)^2 * shortSum (step (j+1)) t - V) / t

theorem window (hl : l ≤ j) (hr : j ≤ r) (hv : V ≤ W)
    (hw : 0 < w)
    (hg : blockTotal (termRange (5*(l+1)) (5*(r+1)) w 850 12) 185 = g)
    (hx : (max 0 (min 0.225 (0.47-0.1*step l))) * payment w + W ≤
       (step l)^2 * (12 * readQ g / 250)) : Credit V j := by
  have hw' : 0 < payment w := by unfold payment; positivity
  have h₁ : ((5*(l+1):ℕ):ℝ)/500 ≤ step (j+1) := by
    unfold step
    push_cast
    linarith only [show (l:ℝ) ≤ j by exact_mod_cast hl]
  have h₂ : step (j+1) ≤ ((5*(r+1):ℕ):ℝ)/500 := by
    unfold step
    push_cast
    linarith only [show (j:ℝ) ≤ r by exact_mod_cast hr]
  have ha : step l ≤ step j := by unfold step; gcongr
  have hlt : max 0 (min (0.225:ℝ) (0.47-0.1*step j)) ≤ max 0 (min (0.225:ℝ) (0.47-0.1*step l)) :=
    max_le_max le_rfl (min_le_min le_rfl (by linarith only [ha]))
  have hh := mul_le_mul (pow_le_pow_left₀ (by unfold step; positivity) ha 2)
    (range_price h₁ h₂ (by decide) hg) (by unfold readQ; positivity) (sq_nonneg _)
  refine ⟨payment w,hw',?_⟩
  rw [le_div_iff₀ hw',le_sub_iff_add_le]
  exact (add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hlt]) hw'.le) hv).trans
    (hx.trans hh)

private theorem reward194 (hl : 194 ≤ j) (hr : j ≤ 196) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=2000000000000000000) (g:=638130625116528332263721948906601) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward197 (hl : 197 ≤ j) (hr : j ≤ 200) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=2000000000000000000) (g:=620496271690505450995295187056395) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward201 (hl : 201 ≤ j) (hr : j ≤ 206) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=2000000000000000000) (g:=594497171959675589823176826600979) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward207 (hl : 207 ≤ j) (hr : j ≤ 214) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=2000000000000000000) (g:=560726084379920049012964210022843) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward215 (hl : 215 ≤ j) (hr : j ≤ 224) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=2000000000000000000) (g:=520025768189101392939394303602843) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward225 (hl : 225 ≤ j) (hr : j ≤ 236) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=2000000000000000000) (g:=473518666704693035502543310426299) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward237 (hl : 237 ≤ j) (hr : j ≤ 248) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=2000000000000000000) (g:=429658065223253841776646743853459) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward249 (hl : 249 ≤ j) (hr : j ≤ 261) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=2000000000000000000) (g:=385199293207310588434164277767391) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward262 (hl : 262 ≤ j) (hr : j ≤ 276) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=3000000000000000000) (g:=403606914925589129029990829318965) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward277 (hl : 277 ≤ j) (hr : j ≤ 292) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=3000000000000000000) (g:=349484811422029219875722937697669) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward293 (hl : 293 ≤ j) (hr : j ≤ 308) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=3000000000000000000) (g:=300755729277667697610167540271542) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward309 (hl : 309 ≤ j) (hr : j ≤ 323) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=3000000000000000000) (g:=259810566542998606702670450670653) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward324 (hl : 324 ≤ j) (hr : j ≤ 337) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=4000000000000000000) (g:=255539542753821647745926059132264) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward338 (hl : 338 ≤ j) (hr : j ≤ 349) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=4000000000000000000) (g:=225730072085900702836047074025358) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward350 (hl : 350 ≤ j) (hr : j ≤ 360) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=4000000000000000000) (g:=200858244683786862098479818100122) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward361 (hl : 361 ≤ j) (hr : j ≤ 369) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=5000000000000000000) (g:=200504549256582094808662931106540) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward370 (hl : 370 ≤ j) (hr : j ≤ 377) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=5000000000000000000) (g:=183618338150716991841944896283645) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward378 (hl : 378 ≤ j) (hr : j ≤ 384) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=6000000000000000000) (g:=183469189767569717033578383992233) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward385 (hl : 385 ≤ j) (hr : j ≤ 390) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=6000000000000000000) (g:=171457760167277201247720459332056) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward391 (hl : 391 ≤ j) (hr : j ≤ 396) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=6000000000000000000) (g:=160092485152897030741817855911270) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward397 (hl : 397 ≤ j) (hr : j ≤ 401) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=8000000000000000000) (g:=170481454598220077935750370973921) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward402 (hl : 402 ≤ j) (hr : j ≤ 406) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=8000000000000000000) (g:=160872167053295757024777917906181) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward407 (hl : 407 ≤ j) (hr : j ≤ 411) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=8000000000000000000) (g:=151711109982159850956546641736536) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward412 (hl : 412 ≤ j) (hr : j ≤ 416) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=8000000000000000000) (g:=142983859437787684400396481544177) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward417 (hl : 417 ≤ j) (hr : j ≤ 421) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=10000000000000000000) (g:=147751564098627968024731634489870) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward422 (hl : 422 ≤ j) (hr : j ≤ 426) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=10000000000000000000) (g:=139126842714584192722287991828836) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward427 (hl : 427 ≤ j) (hr : j ≤ 432) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=12000000000000000000) (g:=139395466162867314024866922428758) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward433 (hl : 433 ≤ j) (hr : j ≤ 439) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=12000000000000000000) (g:=127921257261266918597058476278085) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward440 (hl : 440 ≤ j) (hr : j ≤ 448) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=15000000000000000000) (g:=125254090954012034312589239027895) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward449 (hl : 449 ≤ j) (hr : j ≤ 463) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=24000000000000000000) (g:=125024096797583819796661770416316) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

private theorem reward464 (hl : 464 ≤ j) (hr : j ≤ 469) (hv : V ≤ 0.70) :
    Credit V j := by
  exact window (w:=60000000000000000000) (g:=164135288669025277919008270366620) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q,max_def,min_def])

theorem harmonics (hv : V ≤ 0.70) (hj : 194 ≤ j) : Credit V j := by
  by_cases hj196 : j ≤ 196
  · exact reward194 (by omega) hj196 hv
  by_cases hj200 : j ≤ 200
  · exact reward197 (by omega) hj200 hv
  by_cases hj206 : j ≤ 206
  · exact reward201 (by omega) hj206 hv
  by_cases hj214 : j ≤ 214
  · exact reward207 (by omega) hj214 hv
  by_cases hj224 : j ≤ 224
  · exact reward215 (by omega) hj224 hv
  by_cases hj236 : j ≤ 236
  · exact reward225 (by omega) hj236 hv
  by_cases hj248 : j ≤ 248
  · exact reward237 (by omega) hj248 hv
  by_cases hj261 : j ≤ 261
  · exact reward249 (by omega) hj261 hv
  by_cases hj276 : j ≤ 276
  · exact reward262 (by omega) hj276 hv
  by_cases hj292 : j ≤ 292
  · exact reward277 (by omega) hj292 hv
  by_cases hj308 : j ≤ 308
  · exact reward293 (by omega) hj308 hv
  by_cases hj323 : j ≤ 323
  · exact reward309 (by omega) hj323 hv
  by_cases hj337 : j ≤ 337
  · exact reward324 (by omega) hj337 hv
  by_cases hj349 : j ≤ 349
  · exact reward338 (by omega) hj349 hv
  by_cases hj360 : j ≤ 360
  · exact reward350 (by omega) hj360 hv
  by_cases hj369 : j ≤ 369
  · exact reward361 (by omega) hj369 hv
  by_cases hj377 : j ≤ 377
  · exact reward370 (by omega) hj377 hv
  by_cases hj384 : j ≤ 384
  · exact reward378 (by omega) hj384 hv
  by_cases hj390 : j ≤ 390
  · exact reward385 (by omega) hj390 hv
  by_cases hj396 : j ≤ 396
  · exact reward391 (by omega) hj396 hv
  by_cases hj401 : j ≤ 401
  · exact reward397 (by omega) hj401 hv
  by_cases hj406 : j ≤ 406
  · exact reward402 (by omega) hj406 hv
  by_cases hj411 : j ≤ 411
  · exact reward407 (by omega) hj411 hv
  by_cases hj416 : j ≤ 416
  · exact reward412 (by omega) hj416 hv
  by_cases hj421 : j ≤ 421
  · exact reward417 (by omega) hj421 hv
  by_cases hj426 : j ≤ 426
  · exact reward422 (by omega) hj426 hv
  by_cases hj432 : j ≤ 432
  · exact reward427 (by omega) hj432 hv
  by_cases hj439 : j ≤ 439
  · exact reward433 (by omega) hj439 hv
  by_cases hj448 : j ≤ 448
  · exact reward440 (by omega) hj448 hv
  by_cases hj463 : j ≤ 463
  · exact reward449 (by omega) hj463 hv
  by_cases hj469 : j ≤ 469
  · exact reward464 (by omega) hj469 hv
  have hs : 4.70 ≤ step j := by
    have h : (470:ℝ) ≤ j := by exact_mod_cast (show 470 ≤ j by omega)
    unfold step
    linarith only [h]
  refine ⟨1000000000,by norm_num,?_⟩
  have hp := (short_lower (show (0:ℝ)<1000000000 by norm_num) (step (j+1))).1
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<1000000000)]
  rw [max_eq_left ((min_le_right _ _).trans (by linarith only [hs]))]
  linarith only [mul_nonneg (sq_nonneg (step j)) hp,hs,hv]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows70Support

end
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReserve
open Parameters Local Local.Low TableBound Trace Packet Central Saving
open Saving.Hard.Price.Acc
set_option maxHeartbeats 45000000
set_option maxRecDepth 52000
set_option Elab.async false

open RowsDebit (negative_cos cosHi)

/-- W and A are in thousandths. P and Q are scaled so their product is
    a lower bound for .04² after division by 10⁸. -/
structure Policy where
  L : ℕ
  K : ℕ
  W : ℕ
  A : ℕ
  P : ℕ
  Q : ℕ

def tax (b : Policy) (j : ℕ) :=
  let t := 10*j-b.W
  80*b.A*t+b.P*t*t

def bonus (j : ℕ) := min 225000000 (470000000-1000000*j)
def Angles (b : Policy) : Prop :=
  ∀ j : Fin 194, tax b j.val = 0 ∨
    tax b j.val*10^9 + 10*(b.K-35)*cosHi j.val ≤
      2*b.L*sinLo j.val+4000000000000*j.val*j.val
instance (b : Policy) : Decidable (Angles b) := by unfold Angles;infer_instance

def Late (b : Policy) : Prop :=
  ∀ j : Fin 606, let n := 194+j.val
    tax b n = 0 ∨ tax b n+100+10000000*b.K ≤ 4000*n*(5*b.L+n)+bonus n
instance (b : Policy) : Decidable (Late b) := by unfold Late;infer_instance

def Valid (b : Policy) : Prop :=
  b.K ≤ 70 ∧ b.W ≤ 5000 ∧ b.A ≤ 4200 ∧ 20 ≤ b.P ∧ b.P ≤ 40 ∧ 4000 ≤ b.Q ∧
  160000 ≤ b.P*b.Q ∧ tax b 800+10000000*b.K ≤ 4000*800*(5*b.L+800) ∧
  80*b.A+2*b.P*(8000-b.W) ≤ 640000+2000*b.L ∧ Angles b ∧ Late b
instance (b : Policy) : Decidable (Valid b) := by unfold Valid;infer_instance

def P (b : Policy) : ℝ := (b.P:ℝ)/1000
def Q (b : Policy) : ℝ := (b.Q:ℝ)/100000
def a (b : Policy) : ℝ := (b.A:ℝ)/1000
def w (b : Policy) : ℝ := (b.W:ℝ)/1000
def entry (b : Policy) (j : ℕ) : ℤ := tax b j
def costAt (b : Policy) (t : ℝ) := 0.08*a b*(t-w b)+P b*(t-w b)^2
def slope (b : Policy) := 0.0008+0.08*w b
def tight (b : Policy) (x : ℝ) := slope b*x+Q b*rightPiece (a b) x

structure Facts (b : Policy) : Prop where
  hk : b.K ≤ 70
  hw : w b ≤ 5
  ha : a b ≤ 4.2
  hp : 0.02 ≤ P b
  hp' : P b ≤ 0.04
  hq : 0.04 ≤ Q b
  hpq : 0.0016 ≤ P b*Q b
  hcost : costAt b 8+(b.K:ℝ)/100 ≤ 0.04*8*(2*((b.L:ℝ)/40)+8)
  hder : 0.08*a b+2*P b*(8-w b) ≤ 0.64+0.08*((b.L:ℝ)/40)
  angles : Angles b
  late : Late b

variable {b : Policy} {j k d : ℕ} {x : ℝ}

theorem cost_eq (hj : b.W ≤ 10*j) :
    (tax b j:ℝ)/10^9 = costAt b (step j) := by
  unfold tax costAt a P w step
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hj,Nat.cast_ofNat]
  ring

theorem facts (hb : Valid b) : Facts b := by
  obtain ⟨hk,hw,ha,hp,hp',hq,hpq,h8,hz,he,hl⟩ := hb
  have u₁ := Nat.cast_le (α:=ℝ) |>.mpr hw
  have u₂ := Nat.cast_le (α:=ℝ) |>.mpr ha
  have u₃ := Nat.cast_le (α:=ℝ) |>.mpr hp
  have u₄ := Nat.cast_le (α:=ℝ) |>.mpr hp'
  have u₅ := Nat.cast_le (α:=ℝ) |>.mpr hq
  have u₆ := Nat.cast_le (α:=ℝ) |>.mpr hpq
  have u₇ := Nat.cast_le (α:=ℝ) |>.mpr h8
  have u₈ := Nat.cast_le (α:=ℝ) |>.mpr hz
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : b.W ≤ 8000)] at u₈
  push_cast at u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈
  refine ⟨hk,?_,?_,?_,?_,?_,?_,?_,?_,he,hl⟩
  · unfold w;linarith only [u₁]
  · unfold a;linarith only [u₂]
  · unfold P;linarith only [u₃]
  · unfold P;linarith only [u₄]
  · unfold Q;linarith only [u₅]
  · unfold P Q;linarith only [u₆]
  · have he := cost_eq (j:=800) (by omega : b.W ≤ 10*800)
    rw [show step 800=8 by norm_num [step]] at he
    linarith only [he,u₇]
  · unfold a P w;linarith only [u₈]

theorem before (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K) (hj : j < 194) :
    (tax b j:ℝ)/10^9 ≤ max 0 (firstGrid (((k:ℝ)+1)/100) ((d:ℝ)/40) (step j) (step (j+1))) := by
  rcases hb.angles ⟨j,hj⟩ with hu|hu
  · change tax b j = 0 at hu
    rw [hu,Nat.cast_zero,zero_div]
    exact le_max_left _ _
  apply le_max_of_le_right
  have hx := hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (sinLo j)
     (Nat.mul_le_mul_left 2 hd)) _)
  have hy := Nat.cast_le (α:=ℝ) |>.mpr hx
  push_cast at hy
  obtain ⟨_,hs⟩ := local_wave hj (true_angles ⟨j,hj⟩)
  have hs' := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) d)
  have hc := negative_cos hj hk
  unfold firstGrid
  unfold step at *
  linarith only [hy,hc,hs']


theorem bonus_eq (j : ℕ) :
    (bonus j:ℝ)/10^9 = max 0 (min 0.225 (0.47-0.1*step j)) := by
  unfold bonus step
  rw [Nat.cast_min]
  by_cases hj : 1000000*j ≤ 470000000
  · have ht := Nat.cast_le (α:=ℝ) |>.mpr hj
    push_cast at ht
    rw [Nat.cast_sub hj,max_eq_right (le_min (by norm_num) (by linarith only [ht]))]
    push_cast
    by_cases hl : j ≤ 245
    · have hz : (j:ℝ) ≤ 245 := by exact_mod_cast hl
      rw [min_eq_left (by linarith only [hz]),min_eq_left (by linarith only [hz])]
      norm_num
    have hz : (245:ℝ) ≤ j := by exact_mod_cast (show 245 ≤ j by omega)
    rw [min_eq_right (by linarith only [hz]),min_eq_right (by linarith only [hz])]
    ring
  have ht : (470:ℝ) ≤ j := by exact_mod_cast (show 470 ≤ j by omega)
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,min_eq_right (by positivity),
    zero_div,max_eq_left ((min_le_right _ _).trans (by linarith only [ht]))]

theorem usable (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K) (D : ℝ) :
    ∀ j < 800, ∃ t > 0, (entry b j:ℝ)/10^9 ≤
      entryFloor false (((k:ℝ)+1)/100) ((d:ℝ)/40) D t j := by
  intro j hj
  simp only [entry,Int.cast_natCast]
  by_cases h : j < 194
  · refine ⟨1,one_pos,?_⟩
    simp only [entryFloor,Bool.false_eq_true,if_false,savedLower,if_pos h]
    exact le_max_of_le_right (before hb hd hk h)
  have hlate := hb.late ⟨j-194,by omega⟩
  change tax b (194+(j-194)) = 0 ∨ tax b (194+(j-194))+100+10000000*b.K ≤
    4000*(194+(j-194))*(5*b.L+(194+(j-194)))+bonus (194+(j-194)) at hlate
  rw [show 194+(j-194)=j by omega] at hlate
  rcases hlate with hz|hz
  · refine ⟨1,one_pos,?_⟩
    simp only [entryFloor,Bool.false_eq_true,if_false,savedLower,if_neg h,hz,Nat.cast_zero,zero_div]
    exact le_max_right _ _
  have hK := hb.hk
  have hV : ((k:ℝ)+1)/100 ≤ 0.70 := by
    have he : (k:ℝ) ≤ 69 := by exact_mod_cast (show k≤69 by omega)
    linarith only [he]
  obtain ⟨t,ht,he⟩ := Rows70Support.harmonics (j:=j) hV (by omega)
  refine ⟨t,ht,?_⟩
  simp only [entryFloor,Bool.false_eq_true,if_false]
  apply le_max_of_le_left
  rw [harmonicCell]
  rw [←bonus_eq j] at he
  have h₁ : (b.L:ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : (k:ℝ)+1 ≤ b.K := by exact_mod_cast (show k+1 ≤ b.K by omega)
  have hz' := Nat.cast_le (α:=ℝ) |>.mpr hz
  push_cast at hz'
  unfold step at *
  linarith only [he,h₂,hz',mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) j)]

private theorem young (hb : Facts b) (x t : ℝ) :
    0.08*x*t-P b*t^2 ≤ Q b*x^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < P b by linarith only [hb.hp])
  linarith only [sq_nonneg (P b*t-0.04*x),mul_le_mul_of_nonneg_right hb.hpq (sq_nonneg x)]


private theorem slope_pos (b : Policy) : 0 ≤ slope b := by
  unfold slope w
  positivity

private theorem positive_tight (_hb : Facts b) (hx : 0 ≤ x) :
    0 ≤ tight b x := by
  exact add_nonneg (mul_nonneg (slope_pos b) hx)
    (mul_nonneg (by unfold Q;positivity) (sq_nonneg _))

theorem cost_score (hb : Facts b) (x t : ℝ) (ht : w b ≤ t) :
    0.08*x*(t+0.01)-costAt b t ≤ tight b x := by
  have h := young hb (max (x-a b) 0) (t-w b)
  have h' := mul_le_mul_of_nonneg_right (le_max_left (x-a b) 0) (sub_nonneg.mpr ht)
  unfold costAt tight slope rightPiece
  linarith only [h,h']

theorem point_score (hb : Facts b) (i j : ℕ) :
    (Saving.score (entry b) i j:ℝ)/10^9 ≤ tight b (Saving.knot i) := by
  rw [scale_score,entry,Int.cast_natCast]
  rw [show step (j+1) = step j+0.01 by unfold step;push_cast;ring]
  by_cases ht : b.W ≤ 10*j
  · rw [cost_eq ht]
    apply cost_score hb
    have he := Nat.cast_le (α:=ℝ) |>.mpr ht
    push_cast at he
    unfold w step
    linarith only [he]
  have he := Nat.cast_le (α:=ℝ) |>.mpr (show 10*j ≤ b.W by omega)
  push_cast at he
  have hk : 0 ≤ Saving.knot i := by unfold Saving.knot;positivity
  unfold tight slope w step
  linarith only [mul_le_mul_of_nonneg_left he hk,
    mul_nonneg (show 0 ≤ Q b by unfold Q;positivity) (show 0 ≤ rightPiece (a b) (Saving.knot i) from sq_nonneg _),
    Nat.cast_nonneg (α:=ℝ) (tax b j)]

private theorem far_identity (V d x : ℝ) :
    Saving.far V d x = V + 0.64*(x-d-4) + 0.04*rightPiece (d+8) x := by
  unfold Saving.far rightPiece
  rcases le_total (d+8) x with h|h
  · rw [max_eq_right (by linarith : d+8-x ≤ 0),max_eq_left (by linarith : 0 ≤ x-(d+8))]
    ring
  rw [max_eq_left (by linarith : 0 ≤ d+8-x),max_eq_right (by linarith : x-(d+8) ≤ 0)]
  ring


theorem outside (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K)
    (t : ℝ) (ht : 8 ≤ t) :
    costAt b t+((k:ℝ)+1)/100 ≤ 0.04*t*(2*((d:ℝ)/40)+t) := by
  have h₁ : (b.L:ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : (k:ℝ)+1 ≤ b.K := by exact_mod_cast (show k+1 ≤ b.K by omega)
  have h₃ := hb.hcost
  have h₄ := mul_le_mul_of_nonneg_right hb.hder (sub_nonneg.mpr ht)
  have h₅ := mul_le_mul_of_nonneg_right hb.hp' (sq_nonneg (t-8))
  unfold costAt at h₃ ⊢
  linarith only [h₂,h₃,h₄,h₅,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ t by linarith only [ht])]

theorem far_tight (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K) (hx : 0 ≤ x) :
    Saving.far (((k:ℝ)+1)/100) ((d:ℝ)/40) x ≤ tight b x := by
  rw [far_identity,rightPiece]
  have hw : w b ≤ 8 := by linarith only [hb.hw]
  rcases le_total x ((d:ℝ)/40+8) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [outside hb hd hk 8 le_rfl,cost_score hb x 8 hw,hx]
  rw [max_eq_left (sub_nonneg.mpr h)]
  have hh : 8 ≤ x-(d:ℝ)/40 := by linarith only [h]
  linarith only [outside hb hd hk _ hh,cost_score hb x _ (hw.trans hh),hx]

theorem knot_upper (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K) (i : ℕ) :
    savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) (entry b) i ≤ tight b (Saving.knot i) := by
  have hx : 0 ≤ Saving.knot i := by unfold Saving.knot; positivity
  have he : (winningScore (entry b) i:ℝ)/10^9 ≤ tight b (Saving.knot i) := by
    rw [winningScore,Int.cast_max,Int.cast_zero,←max_div_div_right (by positivity),zero_div]
    exact max_le (positive_tight hb hx) (point_score hb i _)
  simp only [savedCeil,Bool.false_eq_true,false_and,if_false]
  exact max_le he (far_tight hb hd hk hx)

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReserve
end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReserve
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 38000000
set_option maxRecDepth 50000
set_option Elab.async false
variable {b : Policy} {p : Parameters} {n m d k : ℕ} {x lo hi u v V : ℝ}


def envelope (b : Policy) (x : ℝ) :=
  slope b*x+Q b*rightPiece (a b) x+0.000625*Q b+0.10*rightPiece 8 x

theorem whole (b : Policy) (p : Parameters) (r : ℝ) :
    Integrable (fun x => envelope b (x-r)) p.source :=
  (((((Rows60Second.id_int p).sub (integrable_const r)).const_mul _).add
    ((right_integrable p r (a b)).const_mul _)).add (integrable_const _)).add
    ((right_integrable p r 8).const_mul _)

private theorem taylor (s t x : ℝ) :
    rightPiece s t ≤ rightPiece s x + 2*max (x-s) 0*(t-x)+(t-x)^2 := by
  unfold rightPiece
  rcases le_total x s with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    rcases le_total t s with h'|h'
    · rw [max_eq_right (sub_nonpos.mpr h')]
      linarith only [sq_nonneg (t-x)]
    rw [max_eq_left (sub_nonneg.mpr h')]
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h') (show t-s ≤ t-x by linarith only [h]) 2]
  rw [max_eq_left (sub_nonneg.mpr h)]
  rcases le_total t s with h'|h'
  · rw [max_eq_right (sub_nonpos.mpr h')]
    linarith only [sq_nonneg (t-s)]
  rw [max_eq_left (sub_nonneg.mpr h')]
  exact le_of_eq (by ring)


theorem point (hb : Facts b) (he : lo ≤ x) (hf : x ≤ hi)
    (hs : hi ≤ lo+0.05) (hl : lo < hi) (_hx : 0 ≤ x)
    (hu : u ≤ tight b lo) (hv : v ≤ tight b hi) :
    Saving.chord lo hi u v x ≤ envelope b x := by
  have hq : 0 ≤ Q b := by linarith only [hb.hq]
  let m := slope b+Q b*(2*max (x-a b) 0-2*x)
  let c := Q b*(rightPiece (a b) x - 2*max (x-a b) 0*x+x^2)
  have ht (t : ℝ) : tight b t ≤ m*t+Q b*t^2+c := by
    unfold m c tight
    linarith only [mul_le_mul_of_nonneg_left (taylor (a b) t x) hq]
  have h₃ : Saving.chord lo hi u v x ≤
      Saving.chord lo hi (m*lo+Q b*lo^2+c) (m*hi+Q b*hi^2+c) x :=
    add_le_add
     (mul_le_mul_of_nonneg_left (hu.trans (ht lo)) (div_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hl.le)))
     (mul_le_mul_of_nonneg_left (hv.trans (ht hi)) (div_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hl.le)))
  rw [Early.Rows60Extras.chord_quad hl] at h₃
  have h₄ : (x-lo)*(hi-x) ≤ 0.000625 := by
    linarith only [sq_nonneg (x-lo-0.025),mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hs)]
  unfold envelope
  unfold m c at h₃
  linarith only [h₃,mul_le_mul_of_nonneg_left h₄ hq,show 0 ≤ rightPiece 8 x from sq_nonneg _]

theorem sum_upper (hp : p.σ=5) (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K)
    (r : ℝ) (n : ℕ) :
    Saving.hats p r (savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) (entry b)) n +
      (∫ x in Ioi (r+Saving.knot n), envelope b (x-r) ∂p.source) ≤
      ∫ x in Ioi r, envelope b (x-r) ∂p.source := by
  induction n with
  | zero => simp [Saving.hats,Saving.knot]
  | succ n ih =>
    have hl := Rows60Second.rise n
    obtain ⟨hc,he⟩ := Saving.hat_integral hp r
      (savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) (entry b) n)
      (savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) (entry b) (n+1)) hl.le
    have hh := whole b p r
    rw [Saving.split_tail hh (show r+Saving.knot n ≤ r+Saving.knot (n+1) by linarith only [hl])] at ih
    rw [Saving.hats,Finset.sum_range_succ,add_assoc,←he]
    refine le_trans (add_le_add le_rfl (add_le_add ?_ le_rfl)) ih
    apply setIntegral_mono_on hc.integrableOn hh.integrableOn measurableSet_Ioc
    intro x hx
    have hz : 0 ≤ Saving.knot n := by unfold Saving.knot;positivity
    exact point hb (by linarith only [hx.1]) (by linarith only [hx.2])
      (Rows60Second.span n) hl (by linarith only [hx.1,hz])
      (knot_upper hb hd hk _) (knot_upper hb hd hk _)


theorem tail_point (hb : Facts b) (hv : V ≤ 0.70) (hx : 16 ≤ x) :
    V+0.04*x^2 ≤ envelope b x := by
  have h₀ : 0 ≤ x-4.2 := by linarith only [hx]
  have h₁ := pow_le_pow_left₀ h₀ (show x-4.2 ≤ x-a b by linarith only [hb.ha]) 2
  have h₂ := mul_le_mul_of_nonneg_right hb.hq (sq_nonneg (x-a b))
  unfold envelope
  rw [show rightPiece 8 x=(x-8)^2 by rw [rightPiece,max_eq_left (by linarith only [hx])]]
  rw [show rightPiece (a b) x=(x-a b)^2 by rw [rightPiece,max_eq_left (by linarith only [hx,hb.ha])]]
  linarith only [hv,hx,sq_nonneg (x-16),h₁,h₂,hb.hq,
    mul_nonneg (slope_pos b) (show 0 ≤ x by linarith only [hx])]

theorem mean (b : Policy) (hp : p.σ=5) (r : ℝ) :
    (∫ x in Ioi r, envelope b (x-r) ∂p.source)/tail p r =
      slope b*(Calc.rate p r-r)+Q b*rightEffort p r (a b)+0.000625*Q b+
        0.10*rightEffort p r 8 := by
  have ht := trial_right hp r (show 0 ≤ a b by unfold a; positivity)
  have hf := trial_right hp r (by norm_num : (0:ℝ) ≤ 8)
  rw [conditional_formula] at ht hf
  change (∫ x in Ioi r, rightPiece (a b) (x-r) ∂p.source)/tail p r = rightEffort p r (a b) at ht
  change (∫ x in Ioi r, rightPiece 8 (x-r) ∂p.source)/tail p r = rightEffort p r 8 at hf
  have ha : Integrable (fun x => slope b*(x-r)) p.source :=
    ((Rows60Second.id_int p).sub (integrable_const r)).const_mul _
  have hq := (right_integrable p r (a b)).const_mul (Q b)
  have hc := integrable_const (μ:=p.source) (0.000625*Q b)
  have h8 := (right_integrable p r 8).const_mul (0.10:ℝ)
  have hab : Integrable (fun x => slope b*(x-r)+Q b*rightPiece (a b) (x-r)) p.source := ha.add hq
  have habc : Integrable (fun x => slope b*(x-r)+Q b*rightPiece (a b) (x-r)+0.000625*Q b) p.source :=
    hab.add hc
  unfold envelope
  rw [integral_add habc.integrableOn h8.integrableOn,integral_add hab.integrableOn hc.integrableOn,
    integral_add ha.integrableOn hq.integrableOn,setIntegral_const,smul_eq_mul,
    integral_const_mul,integral_const_mul,integral_const_mul,add_div,add_div,add_div,
    mul_div_assoc (slope b),mul_div_assoc (Q b),mul_div_assoc (0.10:ℝ),
    ht,hf,Rows60Second.moment hp,Rows60Second.late,div_self (tpos p r).ne',mul_one]
  change slope b*(Calc.rate p r-r)+Q b*rightEffort p r (a b)+tail p r*(0.000625*Q b)/tail p r+
    0.10*rightEffort p r 8 = _
  rw [mul_div_cancel_left₀ _ (tpos p r).ne']

theorem average (hp : p.σ=5) (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K) (r : ℝ) :
    Saving.Aupper p r (((k:ℝ)+1)/100)
      (savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) (entry b)) ≤
      slope b*(Calc.rate p r-r)+Q b*rightEffort p r (a b)+0.000625*Q b+
        0.10*rightEffort p r 8 := by
  have hh := sum_upper hp hb hd hk r 320
  rw [show Saving.knot 320 = 16 by norm_num [Saving.knot]] at hh
  have hv : ((k:ℝ)+1)/100 ≤ 0.70 := by
    have hK := hb.hk
    have ht : (k:ℝ) ≤ 69 := by exact_mod_cast (show k ≤ 69 by omega)
    linarith only [ht]
  obtain ⟨hi,he⟩ := after_integral hp r (((k:ℝ)+1)/100)
  have hz : after p r (((k:ℝ)+1)/100) ≤ ∫ x in Ioi (r+16), envelope b (x-r) ∂p.source := by
    rw [←he]
    apply setIntegral_mono_on hi.integrableOn (whole b p r).integrableOn measurableSet_Ioi
    intro x hx
    exact tail_point hb hv (by linarith only [mem_Ioi.mp hx])
  unfold Saving.Aupper
  exact (div_le_div_of_nonneg_right ((add_le_add le_rfl hz).trans hh) (tpos p r).le).trans
    (mean b hp r).le

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReserve
end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReserve
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price Calc.Rows60RayCap
open Calc (pt)
open Rows60Rapid (radius width leftRate rightRate rate_left rate_right mean_order price_order)
set_option maxHeartbeats 43000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {b : Policy} {q : Quote} {p : Parameters} {s i j k K r R0 d D u h C E F n m0 : ℕ}

open Wide (BillsWide)

def Strict (b : Policy) (q : Quote) (k r d u h C F : ℕ) : Prop :=
  1000000000*k*q.l + 100000000000*q.p +
    Saving.Hard.Price.scale*(200000*q.j*(d+r+300)+2500000*q.j^2+(80000+8000*b.W)*u+
      1000*b.Q*C+625*b.Q+10000000*F) <
  1000000000*k*Saving.Hard.Price.scale + Saving.Hard.Price.scale*(200000*q.j*h)

def cost (r t : ℕ) := thousand (Calc.charge r (r+t))+1

def Region (b : Policy) (q : Quote) (K r R0 D : ℕ) : Prop :=
  35 ≤ q.m ∧ q.m ≤ 104 ∧ 0 < r ∧
  Strict b q K R0 (25*D) (leftRate r) (rightRate R0) (cost r b.A) (cost r 8000)

instance (b : Policy) (q : Quote) (K r R0 D : ℕ) : Decidable (Region b q K r R0 D) := by
  unfold Region Strict
  infer_instance

private theorem pt_mono {a b : ℕ} (h : a ≤ b) : pt a ≤ pt b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem scalar (_hb : Facts b) (hm : Strict b q k r d u h C F) :
    0 < (1-asDyadic q.l)*floorV k-asDyadic q.p-
      0.08*((q.j:ℝ)/40)*(pt d+0.025-(pt h-pt (r+275)))-
      0.04*((q.j:ℝ)/40)^2-
      (slope b*pt u+Q b*pt C+0.000625*Q b+0.10*pt F) := by
  have hn := Nat.cast_lt (α:=ℝ) |>.mpr hm
  unfold asDyadic floorV pt slope Q w
  norm_num [Saving.Hard.Price.scale] at hn
  push_cast
  linarith only [hn]

private theorem cost_le (hp : p.σ=5) (hr : 0 < r) (t : ℕ) :
    rightEffort p (pt r) (pt t) ≤ pt (cost r t) :=
  (Calc.charge_upper hp hr (Nat.le_add_right r t)
    (show pt r+pt t=pt (r+t) by unfold pt;push_cast;ring)).trans (round_up _).le

theorem uniform (hp : p.σ=5) (hb : Facts b) (hr : 0 < r) (hR : r ≤ R0)
    (hd : b.L ≤ d) (hk : k < b.K) :
    Saving.Aupper p (pt R0) (((k:ℝ)+1)/100) (savedCeil false (((k:ℝ)+1)/100)
      ((d:ℝ)/40) (entry b)) ≤
      slope b*pt (leftRate r)+Q b*pt (cost r b.A)+0.000625*Q b+0.10*pt (cost r 8000) := by
  have hy := (mean_order hp (pt_mono hR)).trans (rate_left hp hr)
  have hs (t : ℕ) := (price_order hp (pt_mono hR)
     (show 0 ≤ pt t by unfold pt; positivity) le_rfl).trans (cost_le hp hr t)
  have hx := hs b.A
  have hf := hs 8000
  rw [show pt 8000=8 by norm_num [pt]] at hf
  change rightEffort p (pt R0) (a b) ≤ pt (cost r b.A) at hx
  exact (average hp hb hd hk (pt R0)).trans
    (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hy (slope_pos b))
      (mul_le_mul_of_nonneg_left hx (by unfold Q;positivity)))
      le_rfl) (mul_le_mul_of_nonneg_left hf (by norm_num)))

theorem reject (hp : p.σ=5) (hb : Facts b) (hq : Extended q) (h : Region b q K r R0 D)
    (hij : j+2 ≤ i) (hi : i ≤ 416)
    (hr₁ : r ≤ radius s j) (hr₂ : radius s j ≤ R0)
    (hlo : b.L ≤ i-j) (hhi : i-j ≤ D)
    (hk₁ : K ≤ k) (hk : k ≤ q.k) (hpr : k < b.K) :
    ¬BillsWide p s i j k q.m := by
  intro hn
  obtain ⟨hm,hM,hr₀,ht⟩ := h
  have hij' : j ≤ i := by omega
  obtain ⟨Y,hbill⟩ := hn _ _ hlo (Or.inl le_rfl : RowsLower.Enough q.m b.L k q.m)
  have hg' : (q.m:ℝ)/10 ≤ (q.m:ℝ)/10 := le_rfl
  have h₁ : 3.5 ≤ (q.m:ℝ)/10 := by
    have hx : (35:ℝ) ≤ q.m := by exact_mod_cast hm
    linarith only [hx]
  have h₂ : (q.m:ℝ)/10 ≤ 10.4 := by
    have hx : (q.m:ℝ) ≤ 104 := by exact_mod_cast hM
    linarith only [hx]
  have h₃ : floorV k+0.01 ≤ ((q.k:ℝ)+1)/100 := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hk
    unfold floorV
    linarith only [hx]
  have h₅ : false = true → floorV k+0.01 ≤ 0.35 := by simp
  have hd₁ : 0 ≤ floorD i j := by
    unfold floorD node
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij') (by norm_num))
  have hd₂ : floorD i j+0.025 ≤ 32 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    unfold floorD node
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) j]
  have hd : floorD i j = ((i-j:ℕ):ℝ)/40 := by
    unfold floorD node
    rw [Nat.cast_sub hij']
    ring
  have he : ((i-j:ℕ):ℝ)/40 = pt (width i j) := by
    unfold pt width
    push_cast
    ring
  have hf : floorV k+0.01 = ((k:ℝ)+1)/100 := by unfold floorV;ring
  have hr : centerLo s+node j=pt (radius s j) := by
    unfold centerLo node pt radius
    push_cast
    ring
  have hr' : centerHi s+(node j+0.025)=pt (radius s j+275) := by
    unfold centerHi centerLo node pt radius
    push_cast
    ring
  obtain ⟨ht₁,ht₂,hb₁,hb₂,hb₃⟩ := allowed80 hq
  obtain ⟨H,W,hh₁,hh₂,hpay⟩ := paid80 hq hg' h₃
  have hs := hbill hd₁ hd₂ h₅
  rw [hd,hf] at hs
  rw [hf] at hh₂
  have hlim := (hs _ (usable hb hlo hpr _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hr,hr'] at hlim
  have hav := uniform hp hb hr₀ hr₁ hlo hpr
  rw [he] at hav hlim
  have hu := mean_order hp (pt_mono (Nat.add_le_add_right hr₂ 275))
  have hs' := sub_le_sub_left (rate_right hp R0) 0
  have hd₃ : pt (width i j) ≤ pt (25*D) := pt_mono (Nat.mul_le_mul_left 25 hhi)
  have hm₁ : pt (width i j)+0.025-(Calc.rate p (pt (radius s j+275))-pt (radius s j+275)) ≤
      pt (25*D)+0.025-(pt (rightRate R0)-pt (R0+275)) := by
    linarith only [hd₃,hu,hs']
  have ho := mul_le_mul_of_nonneg_left hm₁
    (show 0 ≤ 0.08*((q.j:ℝ)/40) by positivity)
  have hv := mul_le_mul_of_nonneg_left
    (show floorV K ≤ floorV k from div_le_div_of_nonneg_right (Nat.cast_le.mpr hk₁) (by norm_num))
    (sub_nonneg.mpr hb₃)
  unfold Calc.rate at ho
  linarith only [hlim,hav,ho,hpay,hv,scalar hb ht]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReserve
end

/- Settle -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReserve
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Rows60Rapid (radius)
open Wide (BillsWide billsWide)
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {s i j k C G d D n J A B r R0 : ℕ}

def Authorize (C G J d k n : ℕ) : Prop :=
  n ≤ G ∨ 20*n ≤ 5*d+4*J ∨ 53*(20*n-5*d)^2+912*C ≤ 912*(400*k+d^2)
instance (C G J d k n : ℕ) : Decidable (Authorize C G J d k n) := by
  unfold Authorize
  infer_instance

structure Conditions (p : Parameters) (s i j k C G : ℕ) : Prop where
  hj : 109 ≤ j
  hJ : j ≤ 181
  hd : 4 ≤ i-j
  hD : i-j ≤ 165
  cap : 400*k+(i-j)*(i-j)<C+(j+1)*(j+1)
  shift : 163 ≤ i
  debit : 4*(j*j) < 2000*(k+1)+5*((i-j+1)*(i-j+1))
  load : k < 51 → 14800 < 100*(i-j+1)+82*(j+1)
  strong : k < 51 → i-j ≤ 48 → 14800 < 100*(i-j+1)+80*(j+1)
  bills : ∀ d J n, d ≤ i-j → J ≤ j → Authorize C G J d k n → BillsWide p s i j k n

theorem issue {T : ℝ → ℝ} {t x q U : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t x)
    (ho : Reach T (R (p.fit T)) x q)
    (hc : Candidate T (R (p.fit T)) x q U)
    (ha : x ∈ Icc (centerLo s) (centerHi s))
    (hh : TieBox i j k q (U-(x+q)) (R (p.fit T) U)) (hij : j ≤ i)
    (hj : 109 ≤ j) (hJ : j ≤ 181) (hU : i ≤ j+165)
    (hr : R (p.fit T) x < (C:ℝ)/40000)
    (hd : 4 ≤ i-j) (hD : 4.11 < U-x)
    (hsmall : k < 51 → 3.700 < U-x-Saving.Near.rate q*q)
    (hg : (G:ℝ)/10 ≤ U-leftSignal T (x+q)) : Conditions p s i j k C G := by
  have hd₀ := hh.dCell
  unfold floorD node at hd₀
  have hq := hh.qCell
  unfold node at hq
  have hI : 163 ≤ i := by
    have h : 162 < i := by
      exact_mod_cast (show (162:ℝ) < i by linarith only [hD,hd₀.2,hq.2])
    omega
  have hL (hk : k < 51) : 14800 < 100*(i-j+1)+82*(j+1) := by
    have hl := hsmall hk
    have h : 3.700 < U-(x+q)+0.82*q := by
      unfold Saving.Near.rate at hl
      split at hl <;> linarith only [hl,ho.lower]
    have he : (14800:ℝ) < 100*(((i-j:ℕ):ℝ)+1)+82*((j:ℝ)+1) := by
      rw [Nat.cast_sub hij]
      linarith only [h,hd₀.2,hq.2]
    exact_mod_cast he
  have hS (hk : k < 51) (h : i-j ≤ 48) : 14800 < 100*(i-j+1)+80*(j+1) := by
    have hl := hsmall hk
    have h' : ((i-j:ℕ):ℝ) ≤ 48 := by exact_mod_cast h
    rw [Nat.cast_sub hij] at h'
    have he : (14800:ℝ) < 100*(((i-j:ℕ):ℝ)+1)+80*((j:ℝ)+1) := by
      rw [Nat.cast_sub hij]
      unfold Saving.Near.rate at hl
      split at hl
      · rename_i h3
        linarith only [h3,h',hl,hd₀.2]
      linarith only [hl,hd₀.2,hq.2]
    exact_mod_cast he
  have hu : 0.8*q ≤ x+q-leftSignal T (x+q) := by
    have h := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
    simp only [sideValue,if_true] at h
    linarith only [h.2.2.2.1]
  have hD₀ : ((i-j:ℕ):ℝ)/40 ≤ U-(x+q) := by
    rw [Nat.cast_sub hij]
    linarith only [hd₀.1]
  refine ⟨hj,hJ,hd,by omega,?_,hI,?_,hL,hS,?_⟩
  · have hv := hh.vCell.1
    unfold floorV at hv
    have hq' : q^2 ≤ (((j:ℝ)+1)/40)^2 :=
      pow_le_pow_left₀ (by linarith only [ho.lower]) (by linarith only [hq.2]) 2
    have h := pow_le_pow_left₀ (by positivity) hD₀ 2
    have he : 400*(k:ℝ)+((i-j:ℕ):ℝ)*((i-j:ℕ):ℝ) < C+((j:ℝ)+1)*(j+1) := by
      linarith only [hr,hq',h,hv,hc.high]
    exact_mod_cast he
  · have hv := hh.vCell.2
    unfold floorV at hv
    have hn : 0 ≤ R (p.fit T) x := integral_nonneg fun _ => sq_nonneg _
    have hq' := pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ)/40) hq.1 2
    have hh' : U-(x+q) ≤ (((i-j:ℕ):ℝ)+1)/40 := by
      rw [Nat.cast_sub hij]
      linarith only [hd₀.2]
    have hh'' := pow_le_pow_left₀ (le_trans (by positivity) hD₀) hh' 2
    have he : 4*((j:ℝ)*j) < 2000*((k:ℝ)+1)+5*((((i-j:ℕ):ℝ)+1)*(((i-j:ℕ):ℝ)+1)) := by
      linarith only [hv,hn,hq',hh'',hc.low]
    exact_mod_cast he
  have h₀ := Wits.Gaussian.V14.Geo.OuterTrial.RowsLower.price_from_trace ho hc hr hh.vCell.1
  intro d J n hdl hJl he
  refine billsWide ht hp hk hi ho hc ha hh hij ?_
  have hD' : (d:ℝ)/40 ≤ U-(x+q) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hdl) (by norm_num)).trans hD₀
  have hU' : 0 ≤ x+q-leftSignal T (x+q) := by linarith only [hu,ho.lower]
  rcases he with he|he|he
  · have hn : (n:ℝ) ≤ G := by exact_mod_cast he
    linarith only [hg,hn]
  · have hn : 20*(n:ℝ) ≤ 5*d+4*J := by exact_mod_cast he
    have hq' : (J:ℝ) ≤ j := by exact_mod_cast hJl
    linarith only [hn,hD',hu,hq',hq.1]
  by_cases h : 20*n ≤ 5*d
  · have hn : 20*(n:ℝ) ≤ 5*d := by exact_mod_cast h
    linarith only [hn,hD',hU']
  have hn := Nat.cast_le (α:=ℝ) |>.mpr he
  push_cast [Nat.cast_sub (show 5*d ≤ 20*n by omega)] at hn
  have h₂ := pow_le_pow_left₀ (by positivity) hD' 2
  by_contra! hx
  have h₃ := pow_le_pow_left₀ hU'
    (show x+q-leftSignal T (x+q) ≤ (20*(n:ℝ)-5*d)/200 by linarith only [hD',hx]) 2
  linarith only [h₀,hn,h₂,h₃]


/-- A price offer used on an interval ending at the supplied upper radius. -/
structure Offer where
  q : Quote
  good : Extended q
  upper : ℕ

def Prices (C G k J D R0 : ℕ) (b : Policy) : ℕ → List Offer → Prop
  | r, [] => R0 < r
  | r, g::gs =>
    g.upper % 25 = 0 ∧ k ≤ g.q.k ∧ Authorize C G J b.L k g.q.m ∧
    Region b g.q k r g.upper D ∧ Prices C G k J D R0 b (g.upper+25) gs

instance (C G k J D R0 : ℕ) (b : Policy) (r : ℕ) (gs : List Offer) :
    Decidable (Prices C G k J D R0 b r gs) := by
  induction gs generalizing r with
  | nil => rw [Prices];infer_instance
  | cons g gs ih =>
    haveI := ih (g.upper+25)
    rw [Prices]
    infer_instance

theorem prices_sound {b : Policy} {gs : List Offer}
    (hp : p.σ=5) (h : Conditions p s i j k C G)
    (hb : Facts b) (hl : b.L ≤ i-j) (hu : i-j ≤ D) (hk : k < b.K) (hj : J ≤ j)
    (hprices : Prices C G k J D R0 b r gs) (hr : r ≤ radius s j)
    (hR : radius s j ≤ R0) : False := by
  induction gs generalizing r with
  | nil =>
    rw [Prices] at hprices
    omega
  | cons g gs ih =>
    rw [Prices] at hprices
    obtain ⟨hm,hk',ha,ht,htail⟩ := hprices
    rcases le_or_gt (radius s j) g.upper with hh|hh
    · have hd := h.hd
      have hu' := h.hD
      have hj' := h.hJ
      exact reject (s:=s) (i:=i) (j:=j) (k:=k) hp hb g.good ht (by omega) (by omega) hr hh hl hu
        le_rfl hk' hk (h.bills b.L J g.q.m hl hj ha)
    apply ih htail
    have hd := Nat.mod_add_div g.upper 25
    unfold radius at hh ⊢
    omega

/-- J is a lower bound on the q-cell throughout the current displacement strip. -/
def FloorOK (C k L D J : ℕ) : Prop :=
  J ≤ 109 ∨ C+J*J ≤ 400*k+L*L ∨ 163 ≥ J+D ∨
    (k < 51 ∧ (100*(D+1)+82*J ≤ 14800 ∨ D ≤ 48 ∧ 100*(D+1)+80*J ≤ 14800))
instance (C k L D J : ℕ) : Decidable (FloorOK C k L D J) := by
  unfold FloorOK
  infer_instance

theorem correct_floor (h : Conditions p s i j k C G)
    (hl : d ≤ i-j) (hu : i-j ≤ D) (hf : FloorOK C k d D J) : J ≤ j := by
  by_contra! hj
  rcases hf with hf|hf|hf|⟨hk,hf⟩
  · exact not_le_of_gt hj (hf.trans h.hj)
  · have hx := h.cap
    have h₁ := Nat.mul_le_mul hl hl
    have h₂ := Nat.mul_le_mul (show j+1 ≤ J by omega) (show j+1 ≤ J by omega)
    omega
  · have hx := h.shift
    omega
  rcases hf with hf|⟨hf,he⟩
  · have hx := h.load hk
    omega
  have hx := h.strong hk (hu.trans hf)
  omega

def FirstOK (C k d J : ℕ) : Prop :=
  d ≤ 4 ∨ FloorOK C k 0 (d-1) J ∧ 2000*(k+1)+5*(d*d) ≤ 4*(J*J)

instance (C k d J : ℕ) : Decidable (FirstOK C k d J) := by
  unfold FirstOK
  infer_instance

theorem first_valid (h : Conditions p s i j k C G) (hf : FirstOK C k d J) :
    d ≤ i-j := by
  rcases hf with he|⟨hf,he⟩
  · exact he.trans h.hd
  by_contra! hx
  have hj := correct_floor h (Nat.zero_le _) (by omega : i-j ≤ d-1) hf
  have hh := Nat.mul_le_mul hj hj
  have hh' := Nat.mul_le_mul (show i-j+1 ≤ d by omega) (show i-j+1 ≤ d by omega)
  have h₀ := h.debit
  omega

structure Strip where
  b : Policy
  D : ℕ
  J : ℕ
  quotes : List Offer

def Schedule (C G k A B : ℕ) : ℕ → List Strip → Prop
  | d, [] => 165 < d ∨ C+182*182 ≤ 400*k+d*d
  | d, a::xs =>
    a.b.L=d ∧ Valid a.b ∧ k < a.b.K ∧ FloorOK C k d a.D a.J ∧
    Prices C G k a.J a.D (radius B 181) a.b (radius A a.J) a.quotes ∧
    Schedule C G k A B (a.D+1) xs

instance (C G k A B d : ℕ) (xs : List Strip) :
    Decidable (Schedule C G k A B d xs) := by
  induction xs generalizing d with
  | nil => rw [Schedule];infer_instance
  | cons a xs ih =>
    haveI := ih (a.D+1)
    rw [Schedule]
    infer_instance

theorem schedule_sound {xs : List Strip}
    (hp : p.σ=5) (h : Conditions p s i j k C G)
    (hA : A ≤ s) (hB : s ≤ B)
    (hs : Schedule C G k A B d xs) (hl : d ≤ i-j) : False := by
  induction xs generalizing d with
  | nil =>
    rw [Schedule] at hs
    rcases hs with hs|hs
    · exact not_le_of_gt hs (hl.trans h.hD)
    have hp' := h.cap
    have hj := h.hJ
    have h₁ := Nat.mul_le_mul hl hl
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 182 by omega) (show j+1 ≤ 182 by omega)
    omega
  | cons a xs ih =>
    rw [Schedule] at hs
    obtain ⟨he,hb,hk,hf,hp',hs'⟩ := hs
    rcases le_or_gt (i-j) a.D with hx|hx
    · have hj := correct_floor h hl hx hf
      have hJ := h.hJ
      exact prices_sound hp h (facts hb) (he.le.trans hl) hx hk hj hp'
        (by unfold radius;omega) (by unfold radius;omega)
    exact ih hs' hx

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReserve
end

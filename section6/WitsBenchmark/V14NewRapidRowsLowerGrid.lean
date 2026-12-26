/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP61Drop
public import WitsBenchmark.V14NewRapidRows34Base
public import WitsBenchmark.V14NewRapidRows34Thirty

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.RowsLower
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 12000000
set_option maxRecDepth 46000
set_option Elab.async false

variable {f T : ℝ → ℝ} {a r q u Q B D v δ : ℝ} {b d i j k t C : ℕ}

/-- The endpoint contribution to the price, expressed in terms of remaining distance. -/
theorem square_upper (hq : 0 ≤ q) (ht : δ ≤ 0.20*q) :
    0.04*q^2-(4/57)*δ^2 ≤ (53/912)*(q-δ)^2 := by
  have h₁ : 0 ≤ q-5*δ := by linarith only [ht]
  have h₂ : 0 ≤ 16.52*q-23.4*δ := by linarith only [hq,ht]
  linarith only [mul_nonneg h₁ h₂]

theorem price_from_trace (ho : Reach T f a q) (hc : Candidate T f a q u)
    (hr : f a < (C:ℝ)/40000) (hv : floorV k ≤ f u) :
    400*(k:ℝ)+1600*(u-(a+q))^2 <
      C+(132500/57)*(a+q-leftSignal T (a+q))^2 := by
  have hh := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hh
  have h := square_upper (by linarith only [ho.lower] : 0 ≤ q) hh.2.2.2.1
  unfold floorV at hv
  linarith only [h,trace_square ho hc.chosen,hr,hv]

/-- For the steep side of an endpoint price bound, a tangent removes the unknown δ. -/
theorem gap_corner (hq : 0 ≤ q) (hQ : q ≤ Q) (hb : 0.8*Q ≤ B) (hB : B ≤ Q)
    (hp : v+(4/57)*δ^2 < 0.04*q^2)
    (ht : 0.04*Q^2 ≤ v+(4/57)*(Q-B)^2) :
    B < q-δ := by
  by_contra! he
  have h₁ : 0 ≤ Q-B := sub_nonneg.mpr hB
  have h₂ : 0 ≤ δ-(Q-B)+(Q-q) := by linarith only [he]
  have h₃ : 0 ≤ 0.04*(Q+q)-(8/57)*(Q-B) := by linarith only [hb,hQ,hq]
  linarith only [hp,ht,mul_nonneg h₁ h₂,
    mul_nonneg (sub_nonneg.mpr hQ) h₃,sq_nonneg (δ-(Q-B))]

def Endpoint (t d k C b : ℕ) : Prop :=
  4*(t+1) ≤ b ∧ b ≤ 5*(t+1) ∧
  57*((t+1)^2+C) ≤ 57*(400*k+d^2)+4*(5*(t+1)-b)^2
instance (t d k C b : ℕ) : Decidable (Endpoint t d k C b) := by
  unfold Endpoint
  infer_instance

theorem endpoint_gap {K : ℕ} (ho : Reach T f a q) (hc : Candidate T f a q u)
    (hr : f a < (C:ℝ)/40000) (hh : TieBox i j k q (u-(a+q)) (f u))
    (hj : j ≤ t) (hi : j ≤ i) (hd : d ≤ i-j) (hk : K ≤ k)
    (he : Endpoint t d K C b) :
    ((5*d+b:ℕ):ℝ)/200 < u-leftSignal T (a+q) := by
  obtain ⟨hl,hu,hc'⟩ := he
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr hl
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr hu
  have h₃ := Nat.cast_le (α:=ℝ) |>.mpr hc'
  have h₄ := Nat.cast_le (α:=ℝ) |>.mpr hj
  have h₅ := Nat.cast_le (α:=ℝ) |>.mpr hd
  have h₆ := Nat.cast_le (α:=ℝ) |>.mpr hk
  push_cast [Nat.cast_sub hi,Nat.cast_sub hu] at h₁ h₂ h₃ h₄ h₅ h₆
  have hq := hh.qCell.2
  have hD := hh.dCell.1
  have hv := hh.vCell.1
  unfold floorV at hv
  unfold floorD node at hD
  unfold node at hq
  have he' : (d:ℝ)/40 ≤ u-(a+q) := by linarith only [h₅,hD]
  have hD' := pow_le_pow_left₀ (by positivity) he' 2
  have h := gap_corner (Q:=((t:ℝ)+1)/40) (B:=(b:ℝ)/200)
    (δ:=leftSignal T (a+q)-a) (v:=f u+0.04*(u-(a+q))^2-(C:ℝ)/40000)
    (by linarith only [ho.lower] : 0 ≤ q) (by linarith only [h₄,hq])
    (by linarith only [h₁]) (by linarith only [h₂])
    (by linarith only [trace_square ho hc.chosen,hr])
    (by linarith only [h₃,hD',hv,h₆])
  push_cast
  linarith only [h,he']
end Wits.Gaussian.V14.Geo.OuterTrial.RowsLower
end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain
open Parameters Local Local.Low TableBound Trace Packet Central Saving Saving.Hard.Price.Acc
set_option maxHeartbeats 45000000
set_option maxRecDepth 52000
set_option Elab.async false
namespace Rows34Support
open Saving.Hard.Price.Acc.Rows60Binary
variable {V : ℝ} {j : ℕ}
private theorem reward194 (hl : 194 ≤ j) (hr : j ≤ 266) (hv : V ≤ 0.35) :
    Credit V j := by
  exact window (w:=2000000000000000000) (g:=368897431777915099489163698574332) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem reward267 (hl : 267 ≤ j) (hr : j ≤ 344) (hv : V ≤ 0.35) :
    Credit V j := by
  exact window (w:=2000000000000000000) (g:=174536588764018753392952944605629) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem reward345 (hl : 345 ≤ j) (hr : j ≤ 404) (hv : V ≤ 0.35) :
    Credit V j := by
  exact window (w:=3000000000000000000) (g:=107514227913700300617896900119602) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem reward405 (hl : 405 ≤ j) (hr : j ≤ 444) (hv : V ≤ 0.35) :
    Credit V j := by
  exact window (w:=5000000000000000000) (g:=82735749468127798712931927869534) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem reward445 (hl : 445 ≤ j) (hr : j ≤ 472) (hv : V ≤ 0.35) :
    Credit V j := by
  exact window (w:=6000000000000000000) (g:=62287264034205206159976011675706) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem reward473 (hl : 473 ≤ j) (hr : j ≤ 493) (hv : V ≤ 0.35) :
    Credit V j := by
  exact window (w:=10000000000000000000) (g:=58558128668218789184144976487693) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem reward494 (hl : 494 ≤ j) (hr : j ≤ 513) (hv : V ≤ 0.35) :
    Credit V j := by
  exact window (w:=15000000000000000000) (g:=52673765693893319279949253906788) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem reward514 (hl : 514 ≤ j) (hr : j ≤ 532) (hv : V ≤ 0.35) :
    Credit V j := by
  exact window (w:=30000000000000000000) (g:=53550294859345855359354964928591) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

theorem reward35 (hv : V ≤ 0.35) (hj : 194 ≤ j) : Credit V j := by
  by_cases hj266 : j ≤ 266
  · exact reward194 (by omega) hj266 hv
  by_cases hj344 : j ≤ 344
  · exact reward267 (by omega) hj344 hv
  by_cases hj404 : j ≤ 404
  · exact reward345 (by omega) hj404 hv
  by_cases hj444 : j ≤ 444
  · exact reward405 (by omega) hj444 hv
  by_cases hj472 : j ≤ 472
  · exact reward445 (by omega) hj472 hv
  by_cases hj493 : j ≤ 493
  · exact reward473 (by omega) hj493 hv
  by_cases hj513 : j ≤ 513
  · exact reward494 (by omega) hj513 hv
  by_cases hj532 : j ≤ 532
  · exact reward514 (by omega) hj532 hv
  have hs : 5.33 ≤ step j := by
    have h : (533:ℝ) ≤ j := by exact_mod_cast (show 533 ≤ j by omega)
    unfold step
    linarith only [h]
  refine ⟨1000000000,by norm_num,?_⟩
  have hp := (short_lower (show (0:ℝ)<1000000000 by norm_num) (step (j+1))).1
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<1000000000)]
  linarith only [mul_nonneg (sq_nonneg (step j)) hp,hs,hv]

end Rows34Support
end Wits.Gaussian.V14.Geo.OuterTrial.Gain
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLower
open Parameters Local Local.Low TableBound Trace Packet Central Saving
open Saving.Hard.Price.Acc
set_option maxHeartbeats 45000000
set_option maxRecDepth 52000
set_option Elab.async false

/-- L is the first displacement cell, K is the excluded risk endpoint.
    The quadratic coefficients are in hundred-thousandths. -/
structure Policy where
  L : ℕ
  K : ℕ
  P : ℕ
  U : ℕ
  Q : ℕ
  A : ℕ
  Z : ℕ

def Angles (b : Policy) : Prop :=
  ∀ j : Fin 194, b.P*j.val*j.val*10^9 ≤
    10*(35-b.K)*cosLo j.val+2*b.L*sinLo j.val+4000000000000*j.val*j.val
instance (b : Policy) : Decidable (Angles b) := by unfold Angles;infer_instance

def Valid (b : Policy) : Prop :=
  b.K ≤ 35 ∧ 4000 ≤ b.P ∧ b.Q ≤ 4000 ∧ b.U ≤ 193 ∧ b.A ≤ 5000 ∧
  16000000 ≤ b.P*b.Q ∧ b.P*b.U = 400*(b.A+50) ∧ b.Z+10*b.U = b.A+50 ∧
  b.Z ≤ 25*b.L ∧ 1000000*b.K+64000*b.Z ≤ 64000*25*b.L+40*b.Z*b.U ∧
  4600+8*b.Z ≤ 200*b.L ∧
  1000000*b.K+10+1940*(4600+8*b.Z) ≤ 24500000+40*b.Z*b.U+1940*200*b.L ∧
  Angles b
instance (b : Policy) : Decidable (Valid b) := by unfold Valid;infer_instance

def P (b : Policy) : ℝ := (b.P:ℝ)/100000
def Q (b : Policy) : ℝ := (b.Q:ℝ)/100000
def y (b : Policy) : ℝ := ((b.A:ℝ)+50)/1000
def z (b : Policy) : ℝ := (b.Z:ℝ)/1000
def w (b : Policy) : ℝ := step b.U
def a (b : Policy) : ℝ := (b.A:ℝ)/1000

structure Facts (b : Policy) : Prop where
  hk : b.K ≤ 35
  hp : 0.04 ≤ P b
  hq : Q b ≤ 0.04
  hw : w b ≤ 1.93
  ha : a b ≤ 5
  hY : y b = a b + 0.05
  hpq : 0.0016 ≤ P b * Q b
  hpw : P b * w b = 0.04*y b
  hqy : 0.04*w b ≤ Q b * y b
  hzw : z b+w b = y b
  hfar : z b ≤ (b.L:ℝ)/40
  hcost : (b.K:ℝ)/100 ≤ 0.64*((b.L:ℝ)/40-z b)+0.04*z b*w b
  slope : 0.046+0.08*z b ≤ 0.002*b.L
  match_at : (b.K:ℝ)/100+0.0000001+1.94*(0.046+0.08*z b) ≤
    0.245+0.04*z b*w b+1.94*(0.002*b.L)
  angles : Angles b

variable {b : Policy} {d k j : ℕ} {x t V : ℝ}

theorem facts (hb : Valid b) : Facts b := by
  obtain ⟨hk,hp,hq,hw,ha,hpq,hpw,hzw,hfar,hcost,hslope,hmatch,hangle⟩ := hb
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr hp
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr hq
  have h₃ := Nat.cast_le (α:=ℝ) |>.mpr hw
  have h₄ := Nat.cast_le (α:=ℝ) |>.mpr ha
  have h₅ := Nat.cast_le (α:=ℝ) |>.mpr hpq
  have h₆ := congrArg (fun n : ℕ => (n:ℝ)) hpw
  have h₇ := congrArg (fun n : ℕ => (n:ℝ)) hzw
  have h₈ := Nat.cast_le (α:=ℝ) |>.mpr hfar
  have h₉ := Nat.cast_le (α:=ℝ) |>.mpr hcost
  have h₁₀ := Nat.cast_le (α:=ℝ) |>.mpr hslope
  have h₁₁ := Nat.cast_le (α:=ℝ) |>.mpr hmatch
  push_cast at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  have hc : 0.0016 ≤ P b*Q b := by unfold P Q;linarith only [h₅]
  have he : P b*w b=0.04*y b := by unfold P w y step;linarith only [h₆]
  have hf : 0.04*w b ≤ Q b*y b := by
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ w b by unfold w step; positivity),congrArg (fun x : ℝ => x*Q b) he]
  refine ⟨hk,?_,?_,?_,?_,?_,hc,he,hf,?_,?_,?_,?_,?_,hangle⟩
  · unfold P;linarith only [h₁]
  · unfold Q;linarith only [h₂]
  · unfold w step;linarith only [h₃]
  · unfold a;linarith only [h₄]
  · unfold a y;ring
  · unfold z w y step;linarith only [h₇]
  · unfold z;linarith only [h₈]
  · unfold z w step;linarith only [h₉]
  · unfold z;linarith only [h₁₀]
  · unfold z w step;linarith only [h₁₁]

def ledger (b : Policy) (j : ℕ) : ℤ :=
  (b.P:ℤ)*j*j - (if b.U < j then ((b.P:ℤ)-4000)*((j:ℤ)-b.U)^2 else 0)

private theorem small (hj : j ≤ b.U) :
    (ledger b j:ℝ)/10^9 = P b*(step j)^2 := by
  rw [ledger,if_neg (by omega),P,step]
  push_cast
  ring

private theorem large (hb : Facts b) (hj : b.U < j) :
    (ledger b j:ℝ)/10^9 = 0.04*(step j)^2+0.08*z b*step j-0.04*z b*w b := by
  have h : P b*w b-0.04*w b = 0.04*z b := by linarith only [hb.hpw,hb.hzw]
  have he := congrArg (fun x : ℝ => x*step j) h
  have hf := congrArg (fun x : ℝ => x*w b) h
  rw [ledger,if_pos hj]
  unfold P w step at he hf
  unfold w step
  push_cast
  linarith only [he,hf]

theorem before (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K) (hj : j < 194) :
    (ledger b j:ℝ)/10^9 ≤ firstGrid (((k:ℝ)+1)/100) ((d:ℝ)/40) (step j) (step (j+1)) := by
  have hp : 4000 ≤ (b.P:ℝ) := by have h := hb.hp;unfold P at h;linarith only [h]
  have he : (ledger b j:ℝ) ≤ ((b.P*j*j:ℕ):ℝ) := by
    unfold ledger
    split
    · push_cast
      linarith only [mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg ((j:ℝ)-b.U))]
    push_cast
    linarith
  have hK := hb.hk
  refine (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 10^9)).trans ?_
  apply angle_grid hj (true_angles ⟨j,hj⟩) (by omega)
  exact (hb.angles ⟨j,hj⟩).trans
    (Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 (show 35-b.K ≤ 34-k by omega)))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hd))) _)

theorem usable (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K) (D : ℝ) :
    ∀ j < 800, ∃ t > 0, (ledger b j:ℝ)/10^9 ≤
      entryFloor false (((k:ℝ)+1)/100) ((d:ℝ)/40) D t j := by
  intro j _
  by_cases hj : j < 194
  · refine ⟨1,one_pos,?_⟩
    simp only [entryFloor,Bool.false_eq_true,if_false,savedLower,if_pos hj]
    exact le_max_of_le_right (le_max_of_le_right (before hb hd hk hj))
  have hK := hb.hk
  have hU : b.U ≤ 193 := by
    have h := hb.hw
    unfold w step at h
    exact_mod_cast (show (b.U:ℝ) ≤ 193 by linarith only [h])
  have hV : ((k:ℝ)+1)/100 ≤ 0.35 := by
    have he : (k:ℝ) ≤ 34 := by exact_mod_cast (show k≤34 by omega)
    linarith only [he]
  obtain ⟨t,ht,he⟩ := Rows34Support.reward35 (j:=j) hV (by omega)
  refine ⟨t,ht,?_⟩
  simp only [entryFloor,Bool.false_eq_true,if_false]
  apply le_max_of_le_left
  rw [large hb (by omega),harmonicCell]
  have h₀ : 1.94 ≤ step j := by
    have hj' : (194:ℝ) ≤ j := by exact_mod_cast (show 194 ≤ j by omega)
    unfold step
    linarith only [hj']
  have h₁ : (b.L:ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : (k:ℝ)+1 ≤ b.K := by exact_mod_cast (show k+1 ≤ b.K by omega)
  linarith only [he,h₂,hb.match_at,mul_le_mul_of_nonneg_right hb.slope (sub_nonneg.mpr h₀),
    mul_le_mul_of_nonneg_right h₁ (by unfold step; positivity : 0 ≤ step j)]

def top (b : Policy) (x : ℝ) :=
  0.0008*x + Q b*x^2 + (0.04-Q b)*rightPiece (y b) x

private theorem young (hb : Facts b) (x t : ℝ) :
    0.08*x*t-P b*t^2 ≤ Q b*x^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < P b by linarith only [hb.hp])
  linarith only [sq_nonneg (P b*t-0.04*x),mul_le_mul_of_nonneg_right hb.hpq (sq_nonneg x)]

private theorem late_top (hb : Facts b) (hx : y b ≤ x) :
    0.0008*x+0.04*(x-z b)^2+0.04*z b*w b ≤ top b x := by
  rw [top,rightPiece,max_eq_left (sub_nonneg.mpr hx)]
  rw [show z b=y b-w b by linarith only [hb.hzw]]
  have he : 0 ≤ 2*x-y b := by
    linarith only [hx,show 0 ≤ y b by unfold y;positivity]
  linarith only [mul_le_mul_of_nonneg_right hb.hqy he]

theorem point_score (hb : Facts b) (i j : ℕ) :
    (Saving.score (ledger b) i j:ℝ)/10^9 ≤ top b (Saving.knot i) := by
  have hs : step (j+1) = step j+0.01 := by unfold step;push_cast;ring
  rw [scale_score,hs]
  have hz := mul_nonneg (sub_nonneg.mpr hb.hq)
    (show 0 ≤ rightPiece (y b) (Saving.knot i) from sq_nonneg _)
  rcases le_or_gt j b.U with hj|hj
  · rw [small hj,top]
    linarith only [young hb (Saving.knot i) (step j),hz]
  rw [large hb hj]
  rcases le_total (Saving.knot i) (y b) with hx|hx
  · have hh : w b ≤ step j := by
      unfold w step
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hj.le) (by norm_num)
    have ht := congrArg (fun z : ℝ => z*w b) hb.hpw
    rw [top]
    linarith only [young hb (Saving.knot i) (w b),hz,ht,
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hh),
      sq_nonneg (step j-w b),congrArg (fun z : ℝ => z*step j) hb.hzw,
      congrArg (fun z : ℝ => z*w b) hb.hzw]
  linarith only [late_top hb hx,sq_nonneg (step j + z b - Saving.knot i)]

private theorem far_identity (V d x : ℝ) :
    Saving.far V d x = V + 0.64*(x-d-4) + 0.04*rightPiece (d+8) x := by
  unfold Saving.far rightPiece
  rcases le_total (d+8) x with h|h
  · rw [max_eq_right (by linarith : d+8-x ≤ 0),max_eq_left (by linarith : 0 ≤ x-(d+8))]
    ring
  rw [max_eq_left (by linarith : 0 ≤ d+8-x),max_eq_right (by linarith : x-(d+8) ≤ 0)]
  ring

theorem positive_top (hb : Facts b) (hx : 0 ≤ x) : 0 ≤ top b x := by
  have haux := sub_nonneg.mpr hb.hq
  have : 0 ≤ Q b := by unfold Q;positivity
  unfold top rightPiece
  positivity

theorem far_upper (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K) (hx : 0 ≤ x) :
    Saving.far (((k:ℝ)+1)/100) ((d:ℝ)/40) x ≤ top b x := by
  have hd' : (b.L:ℝ) ≤ d := by exact_mod_cast hd
  have hv : (k:ℝ)+1 ≤ b.K := by exact_mod_cast (show k+1 ≤ b.K by omega)
  have hh : rightPiece ((d:ℝ)/40+8) x ≤ rightPiece (z b+8) x := by
    unfold rightPiece
    apply pow_le_pow_left₀ (le_max_right _ _)
    exact max_le_max (by linarith only [hd',hb.hfar]) le_rfl
  refine le_trans (b:=Saving.far (0.04*z b*w b) (z b) x) ?_ ?_
  · rw [far_identity,far_identity]
    linarith only [hv,hd',hh,hb.hcost]
  rcases le_total x (y b) with h|h
  · rw [far_identity,rightPiece,max_eq_right (by linarith only [h,hb.hw,hb.hzw] : x-(z b+8) ≤ 0)]
    have hz : z b ≤ 5.05 := by
      linarith only [hb.hzw,hb.hY,hb.ha,show 0 ≤ w b by unfold w step; positivity]
    have hzw := mul_le_mul hz hb.hw (by unfold w step; positivity) (by norm_num)
    refine le_trans ?_ (positive_top hb hx)
    linarith only [hzw,h,hb.hw,hb.hzw]
  rw [Saving.far]
  linarith only [hx,late_top hb h,sq_nonneg (max (z b+8-x) 0)]

theorem knot_upper (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K) (i : ℕ) :
    savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) (ledger b) i ≤ top b (Saving.knot i) := by
  have hx : 0 ≤ Saving.knot i := by unfold Saving.knot; positivity
  have he : (winningScore (ledger b) i:ℝ)/10^9 ≤ top b (Saving.knot i) := by
    rw [winningScore,Int.cast_max,Int.cast_zero,←max_div_div_right (by positivity),zero_div]
    exact max_le (positive_top hb hx) (point_score hb i _)
  simp only [savedCeil,Bool.false_eq_true,false_and,if_false]
  exact max_le he (far_upper hb hd hk hx)

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLower
end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLower
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 38000000
set_option maxRecDepth 50000
set_option Elab.async false
variable {b : Policy} {p : Parameters} {n m d k : ℕ} {x lo hi u v V : ℝ}

def envelope (b : Policy) (x : ℝ) :=
  0.0008*x+Q b*rightPiece 0 x+0.000025+
    (0.04-Q b)*rightPiece (a b) x+0.10*rightPiece 8 x

theorem whole (b : Policy) (p : Parameters) (r : ℝ) :
    Integrable (fun x => envelope b (x-r)) p.source :=
  ((((((Rows60Second.id_int p).sub (integrable_const r)).const_mul _).add
    ((right_integrable p r 0).const_mul _)).add (integrable_const _)).add
    ((right_integrable p r (a b)).const_mul _)).add
    ((right_integrable p r 8).const_mul _)

theorem point (hb : Facts b) (he : lo ≤ x) (hf : x ≤ hi)
    (hs : hi ≤ lo+0.05) (hl : lo < hi) (hx : 0 ≤ x)
    (hu : u ≤ top b lo) (hv : v ≤ top b hi) :
    Saving.chord lo hi u v x ≤ envelope b x := by
  have ht : rightPiece (y b) hi ≤ rightPiece (a b) x := by
    apply pow_le_pow_left₀ (le_max_right _ _) (max_le_max _ le_rfl)
    linarith only [he,hs,hb.hY]
  have hd := (rightUp (y b) hl.le).trans ht
  let t := (0.04-Q b)*rightPiece (a b) x
  have h₁ : u ≤ 0.0008*lo+Q b*lo^2+t := by
    unfold top at hu
    unfold t
    exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hb.hq)))
  have h₂ : v ≤ 0.0008*hi+Q b*hi^2+t := by
    unfold top at hv
    unfold t
    exact hv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hb.hq)))
  have h₃ : Saving.chord lo hi u v x ≤
      Saving.chord lo hi (0.0008*lo+Q b*lo^2+t) (0.0008*hi+Q b*hi^2+t) x :=
    add_le_add
     (mul_le_mul_of_nonneg_left h₁ (div_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hl.le)))
     (mul_le_mul_of_nonneg_left h₂ (div_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hl.le)))
  rw [Early.Rows60Extras.chord_quad hl] at h₃
  have h₄ : (x-lo)*(hi-x) ≤ 0.000625 := by
    linarith only [sq_nonneg (x-lo-0.025),mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hs)]
  rw [envelope,show rightPiece 0 x=x^2 by rw [rightPiece,sub_zero,max_eq_left hx]]
  unfold t at h₃
  linarith only [mul_le_mul_of_nonneg_left h₄ (show 0 ≤ Q b by unfold Q;positivity),
    hb.hq,h₃,show 0 ≤ rightPiece 8 x from sq_nonneg _]

theorem sum_upper (hp : p.σ=5) (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K)
    (r : ℝ) (n : ℕ) :
    Saving.hats p r (savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) (ledger b)) n +
      (∫ x in Ioi (r+Saving.knot n), envelope b (x-r) ∂p.source) ≤
      ∫ x in Ioi r, envelope b (x-r) ∂p.source := by
  induction n with
  | zero => simp [Saving.hats,Saving.knot]
  | succ n ih =>
    have hl := Rows60Second.rise n
    obtain ⟨hc,he⟩ := Saving.hat_integral hp r
      (savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) (ledger b) n)
      (savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) (ledger b) (n+1)) hl.le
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

theorem tail_point (hb : Facts b) (hv : V ≤ 0.35) (hx : 16 ≤ x) :
    V+0.04*x^2 ≤ envelope b x := by
  have h₀ : 0 ≤ x-5 := by linarith only [hx]
  have h₁ := pow_le_pow_left₀ h₀ (show x-5 ≤ x-a b by linarith only [hb.ha]) 2
  have h₂ := pow_le_pow_left₀ h₀ (show x-5 ≤ x by linarith) 2
  rw [envelope,show rightPiece 0 x=x^2 by rw [rightPiece,sub_zero,max_eq_left (by linarith only [hx])],
    show rightPiece (a b) x=(x-a b)^2 by rw [rightPiece,max_eq_left (by linarith only [hx,hb.ha])],
    rightPiece,max_eq_left (by linarith only [hx] : 0 ≤ x-8)]
  linarith only [hv,hx,sq_nonneg (x-16),
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hb.hq),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ Q b by unfold Q; positivity)]

theorem mean (b : Policy) (hp : p.σ=5) (r : ℝ) :
    (∫ x in Ioi r, envelope b (x-r) ∂p.source)/tail p r =
      0.0008*(Calc.rate p r-r)+Q b*rightEffort p r 0+0.000025+
        (0.04-Q b)*rightEffort p r (a b)+0.10*rightEffort p r 8 := by
  have he := trial_right hp r (le_refl (0:ℝ))
  have ht := trial_right hp r (show 0 ≤ a b by unfold a; positivity)
  have hf := trial_right hp r (by norm_num : (0:ℝ) ≤ 8)
  rw [conditional_formula] at ht he hf
  change (∫ x in Ioi r, rightPiece 0 (x-r) ∂p.source)/tail p r = rightEffort p r 0 at he
  change (∫ x in Ioi r, rightPiece (a b) (x-r) ∂p.source)/tail p r = rightEffort p r (a b) at ht
  change (∫ x in Ioi r, rightPiece 8 (x-r) ∂p.source)/tail p r = rightEffort p r 8 at hf
  have ha : Integrable (fun x => 0.0008*(x-r)) p.source :=
    ((Rows60Second.id_int p).sub (integrable_const r)).const_mul _
  have hq := (right_integrable p r 0).const_mul (Q b)
  have hc := integrable_const (μ:=p.source) (0.000025:ℝ)
  have hd := (right_integrable p r (a b)).const_mul (0.04-Q b)
  have h8 := (right_integrable p r 8).const_mul (0.10:ℝ)
  have hab : Integrable (fun x => 0.0008*(x-r)+Q b*rightPiece 0 (x-r)) p.source := ha.add hq
  have habc : Integrable (fun x => 0.0008*(x-r)+Q b*rightPiece 0 (x-r)+0.000025) p.source :=
    hab.add hc
  have habcd : Integrable (fun x => 0.0008*(x-r)+Q b*rightPiece 0 (x-r)+0.000025+
      (0.04-Q b)*rightPiece (a b) (x-r)) p.source := habc.add hd
  unfold envelope
  rw [integral_add habcd.integrableOn h8.integrableOn,
    integral_add habc.integrableOn hd.integrableOn, integral_add hab.integrableOn hc.integrableOn,
    integral_add ha.integrableOn hq.integrableOn,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const_mul,setIntegral_const,smul_eq_mul,add_div,add_div,add_div,add_div,
    mul_div_assoc (0.0008:ℝ),mul_div_assoc (Q b),mul_div_assoc (0.04-Q b),mul_div_assoc (0.10:ℝ),
    he,ht,hf,Rows60Second.moment hp,Rows60Second.late,div_self (tpos p r).ne',mul_one]
  change 0.0008*(Calc.rate p r-r)+Q b*rightEffort p r 0+tail p r*(0.000025)/tail p r+
    (0.04-Q b)*rightEffort p r (a b)+0.10*rightEffort p r 8 = _
  rw [mul_div_cancel_left₀ _ (tpos p r).ne']

theorem average (hp : p.σ=5) (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K) (r : ℝ) :
    Saving.Aupper p r (((k:ℝ)+1)/100)
      (savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) (ledger b)) ≤
      0.0008*(Calc.rate p r-r)+Q b*rightEffort p r 0+0.000025+
        (0.04-Q b)*rightEffort p r (a b)+0.10*rightEffort p r 8 := by
  have hh := sum_upper hp hb hd hk r 320
  rw [show Saving.knot 320 = 16 by norm_num [Saving.knot]] at hh
  have hv : ((k:ℝ)+1)/100 ≤ 0.35 := by
    have hK := hb.hk
    have ht : (k:ℝ) ≤ 34 := by exact_mod_cast (show k ≤ 34 by omega)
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

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLower
end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLower
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price Calc.Rows60RayCap
open Calc (pt)
open Rows60Rapid (radius width leftRate rightRate rate_left rate_right mean_order price_order)
set_option maxHeartbeats 43000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {b : Policy} {q : Quote} {p : Parameters} {s i j k K r R0 d D u h C E F n m0 : ℕ}

def Strict (b : Policy) (q : Quote) (k r d u h C E F : ℕ) : Prop :=
  1000000*k*q.l + 100000000*q.p +
    Saving.Hard.Price.scale*(200*q.j*(d+r+300)+2500*q.j^2+80*u+
      b.Q*E+2500+(4000-b.Q)*C+10000*F) <
  1000000*k*Saving.Hard.Price.scale + Saving.Hard.Price.scale*(200*q.j*h)

def cost (r t : ℕ) := thousand (Calc.charge r (r+t))+1

def Region (b : Policy) (q : Quote) (K r R0 D : ℕ) : Prop :=
  35 ≤ q.m ∧ q.m ≤ 104 ∧ 0 < r ∧
  Strict b q K R0 (25*D) (leftRate r) (rightRate R0) (cost r b.A) (cost r 0) (cost r 8000)

instance (b : Policy) (q : Quote) (K r R0 D : ℕ) : Decidable (Region b q K r R0 D) := by
  unfold Region Strict
  infer_instance

private theorem pt_mono {a b : ℕ} (h : a ≤ b) : pt a ≤ pt b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem scalar (hb : Facts b) (hm : Strict b q k r d u h C E F) :
    0 < (1-asDyadic q.l)*floorV k-asDyadic q.p-
      0.08*((q.j:ℝ)/40)*(pt d+0.025-(pt h-pt (r+275)))-
      0.04*((q.j:ℝ)/40)^2-
      (0.0008*pt u+Q b*pt E+0.000025+(0.04-Q b)*pt C+0.10*pt F) := by
  have he : b.Q ≤ 4000 := by
    have h := hb.hq
    unfold Q at h
    exact_mod_cast (show (b.Q:ℝ) ≤ 4000 by linarith only [h])
  have hn := Nat.cast_lt (α:=ℝ) |>.mpr hm
  unfold asDyadic floorV pt Q
  norm_num [Saving.Hard.Price.scale,Nat.cast_sub he] at hn
  push_cast
  linarith only [hn]

private theorem cost_le (hp : p.σ=5) (hr : 0 < r) (t : ℕ) :
    rightEffort p (pt r) (pt t) ≤ pt (cost r t) :=
  (Calc.charge_upper hp hr (Nat.le_add_right r t)
    (show pt r+pt t=pt (r+t) by unfold pt;push_cast;ring)).trans (round_up _).le

theorem uniform (hp : p.σ=5) (hb : Facts b) (hr : 0 < r) (hR : r ≤ R0)
    (hd : b.L ≤ d) (hk : k < b.K) :
    Saving.Aupper p (pt R0) (((k:ℝ)+1)/100) (savedCeil false (((k:ℝ)+1)/100)
      ((d:ℝ)/40) (ledger b)) ≤
      0.0008*pt (leftRate r)+Q b*pt (cost r 0)+0.000025+
        (0.04-Q b)*pt (cost r b.A)+0.10*pt (cost r 8000) := by
  have hy := (mean_order hp (pt_mono hR)).trans (rate_left hp hr)
  have hs (t : ℕ) := (price_order hp (pt_mono hR)
     (show 0 ≤ pt t by unfold pt; positivity) le_rfl).trans (cost_le hp hr t)
  have he := hs 0
  have hx := hs b.A
  have hf := hs 8000
  rw [show pt 0=0 by norm_num [pt]] at he
  rw [show pt 8000=8 by norm_num [pt]] at hf
  change rightEffort p (pt R0) (a b) ≤ pt (cost r b.A) at hx
  exact (average hp hb hd hk (pt R0)).trans
    (add_le_add (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hy (by norm_num))
      (mul_le_mul_of_nonneg_left he (by unfold Q;positivity)))
      le_rfl) (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hb.hq)))
      (mul_le_mul_of_nonneg_left hf (by norm_num)))

def Enough (m0 d k n : ℕ) : Prop :=
  n ≤ m0 ∨ 20*n ≤ 5*d ∨ 53*(20*n-5*d)^2+912*8800 ≤ 912*(400*k+d^2)
instance (m0 d k n : ℕ) : Decidable (Enough m0 d k n) := by unfold Enough;infer_instance

def Bills (p : Parameters) (s i j k m0 : ℕ) : Prop :=
  ∀ d n : ℕ, d ≤ i-j → Enough m0 d k n →
    ∃ Y : ℝ, SavingLimit p false (centerLo s+node j) (centerHi s+(node j+0.025))
      (floorD i j) (floorD i j+0.025) ((n:ℝ)/10) (floorV k) (floorV k+0.01) Y

theorem bills {T : ℝ → ℝ} {t A x U : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t A)
    (ho : Reach T (R (p.fit T)) A x)
    (hc : Candidate T (R (p.fit T)) A x U)
    (ha : A ∈ Icc (centerLo s) (centerHi s))
    (hh : TieBox i j k x (U-(A+x)) (R (p.fit T) U))
    (hij : j ≤ i) (hg : (m0:ℝ)/10 ≤ U-leftSignal T (A+x)) :
    Bills p s i j k m0 := by
  have hr : R (p.fit T) A < ((8800:ℕ):ℝ)/40000 := by
    norm_num
    linarith only [hi.risk]
  have h₀ := Wits.Gaussian.V14.Geo.OuterTrial.RowsLower.price_from_trace ho hc hr hh.vCell.1
  have hu : 0 ≤ A+x-leftSignal T (A+x) := by
    have h := ho.slab x ⟨by linarith only [ho.lower],le_rfl⟩
    simp only [sideValue,if_true] at h
    linarith only [h.2.2.2.1,ho.lower]
  intro d n hd he
  have hd' : (d:ℝ) ≤ (i:ℝ)-j := by
    rw [←Nat.cast_sub hij]
    exact_mod_cast hd
  have hD : (d:ℝ)/40 ≤ U-(A+x) := by
    have h := hh.dCell.1
    unfold floorD node at h
    linarith only [h,hd']
  have hg' : (n:ℝ)/10 ≤ U-leftSignal T (A+x) := by
    rcases he with he|he|he
    · have hx : (n:ℝ) ≤ m0 := by exact_mod_cast he
      linarith only [hg,hx]
    · have hx : 20*(n:ℝ) ≤ 5*d := by exact_mod_cast he
      linarith only [hx,hD,hu]
    by_cases h : 20*n ≤ 5*d
    · have hx : 20*(n:ℝ) ≤ 5*d := by exact_mod_cast h
      linarith only [hx,hD,hu]
    have hn := Nat.cast_le (α:=ℝ) |>.mpr he
    push_cast [Nat.cast_sub (show 5*d ≤ 20*n by omega)] at hn
    have h₂ := pow_le_pow_left₀ (by positivity) hD 2
    by_contra! hx
    have h₃ := pow_le_pow_left₀ hu
      (show A+x-leftSignal T (A+x) ≤ (20*(n:ℝ)-5*d)/200 by linarith only [hD,hx]) 2
    linarith only [h₀,hn,h₂,h₃]
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  exact ⟨_,saving_limit ht hp hk' hc.chosen
    ⟨add_le_add ha.1 hh.qCell.1,add_le_add ha.2 hh.qCell.2.le⟩
    (Ico_subset_Icc_self hh.dCell) (Ico_subset_Icc_self hh.vCell) hg'
    (next:=false) (by simp)⟩

theorem reject (hp : p.σ=5) (hb : Facts b) (hq : Good q) (h : Region b q K r R0 D)
    (hg : Enough m0 b.L k q.m) (hij : j+2 ≤ i) (hi : i ≤ 416)
    (hr₁ : r ≤ radius s j) (hr₂ : radius s j ≤ R0)
    (hlo : b.L ≤ i-j) (hhi : i-j ≤ D)
    (hk₁ : K ≤ k) (hk : k ≤ q.k) (hpr : k < b.K) :
    ¬Bills p s i j k m0 := by
  intro hn
  obtain ⟨hm,hM,hr₀,ht⟩ := h
  have hij' : j ≤ i := by omega
  obtain ⟨Y,hbill⟩ := hn _ _ hlo hg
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
  obtain ⟨ht₁,ht₂,hb₁,hb₂,hb₃⟩ := allowed hq
  obtain ⟨H,W,hh₁,hh₂,hpay⟩ := paid hq hg' h₃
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

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsLower

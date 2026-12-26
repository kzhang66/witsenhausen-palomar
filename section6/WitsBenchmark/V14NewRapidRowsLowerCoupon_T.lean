/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14NewRapidRowsLowerBands_T
public import WitsBenchmark.BP_V14NewRapidRows60Pack5_M

@[expose] public section

/- Coupon -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsCredit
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
  e : ℕ

def Angles (b : Policy) : Prop :=
  ∀ j : Fin 194, (b.P*j.val*j.val-10*b.e)*10^9 ≤
    10*(35-b.K)*cosLo j.val+2*b.L*sinLo j.val+4000000000000*j.val*j.val
instance (b : Policy) : Decidable (Angles b) := by unfold Angles;infer_instance

def Valid (b : Policy) : Prop :=
  b.K ≤ 35 ∧ 4000 ≤ b.P ∧ b.Q ≤ 4000 ∧ b.U ≤ 193 ∧ b.A ≤ 5000 ∧
  16000000 ≤ b.P*b.Q ∧ b.P*b.U = 400*(b.A) ∧ b.Z+10*b.U = b.A ∧
  b.Z ≤ 25*b.L ∧ 1000000*b.K+64000*b.Z ≤ 64000*25*b.L+40*b.Z*b.U ∧
  4600+8*b.Z ≤ 200*b.L ∧
  1000000*b.K+10+1940*(4600+8*b.Z) ≤ 24500000+40*b.Z*b.U+1940*200*b.L ∧
  Angles b
instance (b : Policy) : Decidable (Valid b) := by unfold Valid;infer_instance

def P (b : Policy) : ℝ := (b.P:ℝ)/100000
def Q (b : Policy) : ℝ := (b.Q:ℝ)/100000
def y (b : Policy) : ℝ := ((b.A:ℝ))/1000
def z (b : Policy) : ℝ := (b.Z:ℝ)/1000
def w (b : Policy) : ℝ := step b.U
def a (b : Policy) : ℝ := (b.A:ℝ)/1000

structure Facts (b : Policy) : Prop where
  hk : b.K ≤ 35
  hp : 0.04 ≤ P b
  hq : Q b ≤ 0.04
  hw : w b ≤ 1.93
  ha : a b ≤ 5
  hY : y b = a b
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
  · rfl
  · unfold z w y step;linarith only [h₇]
  · unfold z;linarith only [h₈]
  · unfold z w step;linarith only [h₉]
  · unfold z;linarith only [h₁₀]
  · unfold z w step;linarith only [h₁₁]

def bill (b : Policy) := (b.e:ℝ)/10^8
private theorem bill_nonneg (b : Policy) : 0 ≤ bill b := by unfold bill; positivity

def ledger (b : Policy) (j : ℕ) : ℤ :=
  (b.P:ℤ)*j*j - (if b.U < j then ((b.P:ℤ)-4000)*((j:ℤ)-b.U)^2 else 0) - 10*(b.e:ℤ)

private theorem small (hj : j ≤ b.U) :
    (ledger b j:ℝ)/10^9 = P b*(step j)^2-bill b := by
  rw [ledger,if_neg (by omega),P,step,bill]
  push_cast
  ring

private theorem large (hb : Facts b) (hj : b.U < j) :
    (ledger b j:ℝ)/10^9 = 0.04*(step j)^2+0.08*z b*step j-0.04*z b*w b-bill b := by
  have h : P b*w b-0.04*w b = 0.04*z b := by linarith only [hb.hpw,hb.hzw]
  have he := congrArg (fun x : ℝ => x*step j) h
  have hf := congrArg (fun x : ℝ => x*w b) h
  rw [ledger,if_pos hj,bill]
  unfold P w step at he hf
  unfold w step
  push_cast
  linarith only [he,hf]

theorem before (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K) (hj : j < 194) :
    (ledger b j:ℝ)/10^9 ≤ firstGrid (((k:ℝ)+1)/100) ((d:ℝ)/40) (step j) (step (j+1)) := by
  have hp : 4000 ≤ (b.P:ℝ) := by have h := hb.hp;unfold P at h;linarith only [h]
  have he : (ledger b j:ℝ) ≤ ((b.P*j*j-10*b.e:ℕ):ℝ) := by
    have h : (b.P:ℝ)*j*j-10*b.e ≤ ((b.P*j*j-10*b.e:ℕ):ℝ) := by
      have hx : b.P*j*j ≤ b.P*j*j-10*b.e+10*b.e := by omega
      have ht := Nat.cast_le (α:=ℝ) |>.mpr hx
      push_cast at ht
      linarith only [ht]
    refine le_trans ?_ h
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
  linarith only [bill_nonneg b,he,h₂,hb.match_at,mul_le_mul_of_nonneg_right hb.slope (sub_nonneg.mpr h₀),
    mul_le_mul_of_nonneg_right h₁ (by unfold step; positivity : 0 ≤ step j)]

def top (b : Policy) (x : ℝ) :=
  0.0008*x + Q b*x^2 + (0.04-Q b)*rightPiece (y b) x + bill b

private theorem young (hb : Facts b) (x t : ℝ) :
    0.08*x*t-P b*t^2 ≤ Q b*x^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < P b by linarith only [hb.hp])
  linarith only [sq_nonneg (P b*t-0.04*x),mul_le_mul_of_nonneg_right hb.hpq (sq_nonneg x)]

private theorem late_top (hb : Facts b) (hx : y b ≤ x) :
    0.0008*x+0.04*(x-z b)^2+0.04*z b*w b + bill b ≤ top b x := by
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
  unfold top rightPiece bill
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
  linarith only [bill_nonneg b,hx,late_top hb h,sq_nonneg (max (z b+8-x) 0)]

theorem knot_upper (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K) (i : ℕ) :
    savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) (ledger b) i ≤ top b (Saving.knot i) := by
  have hx : 0 ≤ Saving.knot i := by unfold Saving.knot; positivity
  have he : (winningScore (ledger b) i:ℝ)/10^9 ≤ top b (Saving.knot i) := by
    rw [winningScore,Int.cast_max,Int.cast_zero,←max_div_div_right (by positivity),zero_div]
    exact max_le (positive_top hb hx) (point_score hb i _)
  simp only [savedCeil,Bool.false_eq_true,false_and,if_false]
  exact max_le he (far_upper hb hd hk hx)

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsCredit
end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsCredit
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 38000000
set_option maxRecDepth 50000
set_option Elab.async false
variable {b : Policy} {p : Parameters} {n m d k : ℕ} {x lo hi u v V : ℝ}

def envelope (b : Policy) (x : ℝ) :=
  0.0008*x+Q b*rightPiece 0 x+(0.000025+bill b)+
    (0.04-Q b)*rightPiece (a b) x+0.10*rightPiece 8 x

theorem whole (b : Policy) (p : Parameters) (r : ℝ) :
    Integrable (fun x => envelope b (x-r)) p.source :=
  ((((((Rows60Second.id_int p).sub (integrable_const r)).const_mul _).add
    ((right_integrable p r 0).const_mul _)).add (integrable_const _)).add
    ((right_integrable p r (a b)).const_mul _)).add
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
    (hs : hi ≤ lo+0.05) (hl : lo < hi) (hx : 0 ≤ x)
    (hu : u ≤ top b lo) (hv : v ≤ top b hi) :
    Saving.chord lo hi u v x ≤ envelope b x := by
  let m := 0.0008 + (0.04-Q b)*(2*max (x-y b) 0-2*x)
  let c := bill b + (0.04-Q b)*(rightPiece (y b) x - 2*max (x-y b) 0*x + x^2)
  have ht (t : ℝ) : top b t ≤ m*t+0.04*t^2+c := by
    unfold m c top
    linarith only [mul_le_mul_of_nonneg_left (taylor (y b) t x) (sub_nonneg.mpr hb.hq)]
  have h₃ : Saving.chord lo hi u v x ≤
      Saving.chord lo hi (m*lo+0.04*lo^2+c) (m*hi+0.04*hi^2+c) x :=
    add_le_add
     (mul_le_mul_of_nonneg_left (hu.trans (ht lo)) (div_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hl.le)))
     (mul_le_mul_of_nonneg_left (hv.trans (ht hi)) (div_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hl.le)))
  rw [Early.Rows60Extras.chord_quad hl] at h₃
  have h₄ : (x-lo)*(hi-x) ≤ 0.000625 := by
    linarith only [sq_nonneg (x-lo-0.025),mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hs)]
  rw [envelope,show rightPiece 0 x=x^2 by rw [rightPiece,sub_zero,max_eq_left hx],←hb.hY]
  unfold m c at h₃
  linarith only [h₃,h₄,show 0 ≤ rightPiece 8 x from sq_nonneg _]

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
  linarith only [bill_nonneg b,hv,hx,sq_nonneg (x-16),
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hb.hq),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ Q b by unfold Q; positivity)]

theorem mean (b : Policy) (hp : p.σ=5) (r : ℝ) :
    (∫ x in Ioi r, envelope b (x-r) ∂p.source)/tail p r =
      0.0008*(Calc.rate p r-r)+Q b*rightEffort p r 0+(0.000025+bill b)+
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
  have hc := integrable_const (μ:=p.source) ((0.000025+bill b):ℝ)
  have hd := (right_integrable p r (a b)).const_mul (0.04-Q b)
  have h8 := (right_integrable p r 8).const_mul (0.10:ℝ)
  have hab : Integrable (fun x => 0.0008*(x-r)+Q b*rightPiece 0 (x-r)) p.source := ha.add hq
  have habc : Integrable (fun x => 0.0008*(x-r)+Q b*rightPiece 0 (x-r)+(0.000025+bill b)) p.source :=
    hab.add hc
  have habcd : Integrable (fun x => 0.0008*(x-r)+Q b*rightPiece 0 (x-r)+(0.000025+bill b)+
      (0.04-Q b)*rightPiece (a b) (x-r)) p.source := habc.add hd
  unfold envelope
  rw [integral_add habcd.integrableOn h8.integrableOn,
    integral_add habc.integrableOn hd.integrableOn, integral_add hab.integrableOn hc.integrableOn,
    integral_add ha.integrableOn hq.integrableOn,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const_mul,setIntegral_const,smul_eq_mul,add_div,add_div,add_div,add_div,
    mul_div_assoc (0.0008:ℝ),mul_div_assoc (Q b),mul_div_assoc (0.04-Q b),mul_div_assoc (0.10:ℝ),
    he,ht,hf,Rows60Second.moment hp,Rows60Second.late,div_self (tpos p r).ne',mul_one]
  change 0.0008*(Calc.rate p r-r)+Q b*rightEffort p r 0+tail p r*((0.000025+bill b))/tail p r+
    (0.04-Q b)*rightEffort p r (a b)+0.10*rightEffort p r 8 = _
  rw [mul_div_cancel_left₀ _ (tpos p r).ne']

theorem average (hp : p.σ=5) (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K) (r : ℝ) :
    Saving.Aupper p r (((k:ℝ)+1)/100)
      (savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) (ledger b)) ≤
      0.0008*(Calc.rate p r-r)+Q b*rightEffort p r 0+(0.000025+bill b)+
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

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsCredit
end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsCredit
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
      b.Q*E+2500+b.e+(4000-b.Q)*C+10000*F) <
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
      (0.0008*pt u+Q b*pt E+(0.000025+bill b)+(0.04-Q b)*pt C+0.10*pt F) := by
  have he : b.Q ≤ 4000 := by
    have h := hb.hq
    unfold Q at h
    exact_mod_cast (show (b.Q:ℝ) ≤ 4000 by linarith only [h])
  have hn := Nat.cast_lt (α:=ℝ) |>.mpr hm
  unfold asDyadic floorV pt Q bill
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
      0.0008*pt (leftRate r)+Q b*pt (cost r 0)+(0.000025+bill b)+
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

theorem reject (hp : p.σ=5) (hb : Facts b) (hq : Good q) (h : Region b q K r R0 D)
    (hij : j+2 ≤ i) (hi : i ≤ 416)
    (hr₁ : r ≤ radius s j) (hr₂ : radius s j ≤ R0)
    (hlo : b.L ≤ i-j) (hhi : i-j ≤ D)
    (hk₁ : K ≤ k) (hk : k ≤ q.k) (hpr : k < b.K) :
    ¬RowsLower.Bills p s i j k q.m := by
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

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsCredit
end

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsCredit
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 35000000
set_option maxRecDepth 52000
set_option Elab.async false
variable {p : Parameters} {s i j k C : ℕ}

def Qualify (C d k n : ℕ) : Prop :=
  n ≤ 43 ∨ (80 ≤ d ∧ n ≤ 44) ∨ 20*n ≤ 5*d ∨
    53*(20*n-5*d)^2+912*C ≤ 912*(400*k+d^2)

instance (C d k n : ℕ) : Decidable (Qualify C d k n) := by
  unfold Qualify
  infer_instance

def Fund (p : Parameters) (s i j k C : ℕ) : Prop :=
  ∀ d n : ℕ, d ≤ i-j → Qualify C d k n → RowsLower.Bills p s i j k n

theorem fund {T : ℝ → ℝ} {t A x U : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t A)
    (ho : Reach T (R (p.fit T)) A x)
    (hc : Candidate T (R (p.fit T)) A x U)
    (ha : A ∈ Icc (centerLo s) (centerHi s))
    (hh : TieBox i j k x (U-(A+x)) (R (p.fit T) U)) (hij : j ≤ i)
    (hr : R (p.fit T) A < (C:ℝ)/40000)
    (hg : 4.3 ≤ U-leftSignal T (A+x))
    (hl : x ≤ 3 → 4.4 ≤ U-leftSignal T (A+x)) :
    400*k+(i-j)*(i-j) < C+(j+1)*(j+1) ∧ Fund p s i j k C := by
  have hu : 0.8*x ≤ A+x-leftSignal T (A+x) := by
    have h := ho.slab x ⟨by linarith only [ho.lower],le_rfl⟩
    simp only [sideValue,if_true] at h
    linarith only [h.2.2.2.1]
  have hD₀ : ((i-j:ℕ):ℝ)/40 ≤ U-(A+x) := by
    have h := hh.dCell.1
    unfold floorD node at h
    rw [Nat.cast_sub hij]
    linarith only [h]
  constructor
  · have hq := hh.qCell.2
    have hv := hh.vCell.1
    unfold floorV at hv
    unfold node at hq
    have hq' : x^2 ≤ (((j:ℝ)+1)/40)^2 := by
      exact pow_le_pow_left₀ (by linarith only [ho.lower]) (by linarith only [hq]) 2
    have hd := pow_le_pow_left₀ (by positivity) hD₀ 2
    have he : 400*(k:ℝ)+((i-j:ℕ):ℝ)*((i-j:ℕ):ℝ) < C+((j:ℝ)+1)*(j+1) := by
      linarith only [hr,hq',hd,hv,hc.high]
    exact_mod_cast he
  have h₀ := Wits.Gaussian.V14.Geo.OuterTrial.RowsLower.price_from_trace ho hc hr hh.vCell.1
  intro d n hd he
  refine RowsLower.bills ht hp hk hi ho hc ha hh hij ?_
  have hD : (d:ℝ)/40 ≤ U-(A+x) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hd) (by norm_num)).trans hD₀
  have hU : 0 ≤ A+x-leftSignal T (A+x) := by linarith only [hu,ho.lower]
  rcases he with he|⟨hd',he⟩|he|he
  · have hx : (n:ℝ) ≤ 43 := by exact_mod_cast he
    linarith only [hg,hx]
  · have hx : (n:ℝ) ≤ 44 := by exact_mod_cast he
    have hw : (80:ℝ) ≤ d := by exact_mod_cast hd'
    rcases le_total x 3 with hx'|hx'
    · linarith only [hx,hl hx']
    linarith only [hx,hx',hu,hw,hD]
  · have hx : 20*(n:ℝ) ≤ 5*d := by exact_mod_cast he
    linarith only [hx,hD,hU]
  by_cases h : 20*n ≤ 5*d
  · have hx : 20*(n:ℝ) ≤ 5*d := by exact_mod_cast h
    linarith only [hx,hD,hU]
  have hn := Nat.cast_le (α:=ℝ) |>.mpr he
  push_cast [Nat.cast_sub (show 5*d ≤ 20*n by omega)] at hn
  have h₂ := pow_le_pow_left₀ (by positivity) hD 2
  by_contra! hx
  have h₃ := pow_le_pow_left₀ hU
    (show A+x-leftSignal T (A+x) ≤ (20*(n:ℝ)-5*d)/200 by linarith only [hD,hx]) 2
  linarith only [h₀,hn,h₂,h₃]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsCredit
end

/- Edge28 -/
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsNorthOrders.north43_28_36
private theorem trial0 : blockTotal (blockTerm 43 67523562036997439488 665) 133 = 2559819416570645154662686347278 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 43 67523562036997439488 665) (133+x)) 133 = 41710186570693595883819342231098 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 43 67523562036997439488 665) (266+x)) 133 = 436495502643067317088587290119703 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 43 67523562036997439488 665) (399+x)) 133 = 2485962536307684628210924672827213 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 43 67523562036997439488 665) (532+x)) 133 = 2842900288960824872846659856609315 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 43 1014570924054025472 36 712 (fun _ => (665,67523562036997439488))) (0+x)) 100 = 54280457093492868955464455901600667154437643633726766574224 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 36 712 (fun _ => (665,67523562036997439488))) (0+x)) (100+x)) 100 = 788891891265394598362856224675346901678599373462728174376348 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 36 712 (fun _ => (665,67523562036997439488))) (0+x)) (200+x)) 100 = 9118220823610001030473433211400536153401586310950385953173363 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 36 712 (fun _ => (665,67523562036997439488))) (0+x)) (300+x)) 100 = 84867321505867159100895521303903332553852604861396558807594348 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 36 712 (fun _ => (665,67523562036997439488))) (0+x)) (400+x)) 100 = 652086089402946901306149650771628176913061052223138287360515896 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 43 1014570924054025472 36 712 (fun _ => (665,67523562036997439488))) (500+x)) 100 = 4392033068937948389813883336221033073400614337844680897726665008 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 36 712 (fun _ => (665,67523562036997439488))) (500+x)) (100+x)) 100 = 32629382728808966307437007755158287855034785949500452965758127306 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 36 712 (fun _ => (665,67523562036997439488))) (500+x)) (200+x)) 100 = 62737736934596808485947574374739562254776748529273774160331996589 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 36 712 (fun _ => (665,67523562036997439488))) (500+x)) (300+x)) 100 = 12782675009736800186553344624838010066360299513432359202443498429 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 36 712 (fun _ => (665,67523562036997439488))) (500+x)) (400+x)) 100 = 1955189959661096196463142760618872275055887347390477655229210209 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 43 1014570924054025472 36 712 (fun _ => (665,67523562036997439488))) (1000+x)) 100 = 236425527890446322564847938289163240605941315930868588081932320 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 36 712 (fun _ => (665,67523562036997439488))) (1000+x)) (100+x)) 100 = 22459796791198972731608952150504165477219102085129318140477809 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 36 712 (fun _ => (665,67523562036997439488))) (1000+x)) (200+x)) 100 = 1668944336466040087781559700372925957793853166868949391202579 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 36 712 (fun _ => (665,67523562036997439488))) (1000+x)) (300+x)) 100 = 96945880697128677017951545095641767568686689398697658141548 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 36 712 (fun _ => (665,67523562036997439488))) (1000+x)) (400+x)) 100 = 4401025568954495126693084783099179612768769125533070372537 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 43 1014570924054025472 36 712 (fun _ => (665,67523562036997439488))) (1500+x)) 100 = 156107948193248142099354828045229544981568051823691524942 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 36 712 (fun _ => (665,67523562036997439488))) (1500+x)) (100+x)) 100 = 4325709726739429314209912231972802458420790680758742010 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 36 712 (fun _ => (665,67523562036997439488))) (1500+x)) (200+x)) 100 = 93620025539055074747443848059779926335277505895384977 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 36 712 (fun _ => (665,67523562036997439488))) (1500+x)) (300+x)) 100 = 1582269005071565948645651129949756316884297810421972 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 36 712 (fun _ => (665,67523562036997439488))) (1500+x)) (400+x)) 100 = 20879348868161802155867232655106829908086058604849 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsNorthOrders.north43_28_36
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsNorthOrders.north44_28_30
private theorem trial0 : blockTotal (blockTerm 44 86701969880810192896 650) 130 = 2496026070678061087690411973052 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 44 86701969880810192896 650) (130+x)) 130 = 38698946814324390092321409253745 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 44 86701969880810192896 650) (260+x)) 130 = 393741605848371994236456868849918 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 44 86701969880810192896 650) (390+x)) 130 = 2302923439716346669337564308162872 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 44 86701969880810192896 650) (520+x)) 130 = 3124211185124189381199480768022053 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,86701969880810192896))) (0+x)) 100 = 89023284992791184180590016200012983814613212470791460361398 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,86701969880810192896))) (0+x)) (100+x)) 100 = 1218208648171025568720338317499277097530585624335259044079675 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,86701969880810192896))) (0+x)) (200+x)) 100 = 13319846881771860778248419718197773843350562363754926607726461 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,86701969880810192896))) (0+x)) (300+x)) 100 = 118068033082869917956667108724205600748128471678485613814695300 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,86701969880810192896))) (0+x)) (400+x)) 100 = 873491971543734476645150695062147817123125520535854166289081378 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,86701969880810192896))) (500+x)) 100 = 5803314729520780975970847190944592034060910069035245300589406715 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,86701969880810192896))) (500+x)) (100+x)) 100 = 46678498500820743382932956942537801587150028026661240543113579077 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,86701969880810192896))) (500+x)) (200+x)) 100 = 47683559431459665781545825825469839856412519123516647759850961997 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,86701969880810192896))) (500+x)) (300+x)) 100 = 9058040597082143560036668550938958547284851927435493964653232387 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,86701969880810192896))) (500+x)) (400+x)) 100 = 1320600784166744836724204885778268234253531899548797072498169663 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,86701969880810192896))) (1000+x)) 100 = 152152850479719239333278615766951196631535556645641137095067552 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,86701969880810192896))) (1000+x)) (100+x)) 100 = 13762274666193576475882315730776627821977760158763791282516438 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,86701969880810192896))) (1000+x)) (200+x)) 100 = 973527809615458313361672874713060093432061286638973567443967 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,86701969880810192896))) (1000+x)) (300+x)) 100 = 53830825361945045870794265960098737743512029149181248877439 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,86701969880810192896))) (1000+x)) (400+x)) 100 = 2326118842792978747559602265166394142708846721624787570442 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,86701969880810192896))) (1500+x)) 100 = 78534774196369547665508538270807804281828691061553850387 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,86701969880810192896))) (1500+x)) (100+x)) 100 = 2071269627856864943100299273957572218588258545193970950 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,86701969880810192896))) (1500+x)) (200+x)) 100 = 42665245470790335732855414417032602603610766699379991 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,86701969880810192896))) (1500+x)) (300+x)) 100 = 686272683184183781043355910133373943962360788271120 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 44 1291272085159668992 30 696 (fun _ => (650,86701969880810192896))) (1500+x)) (400+x)) 100 = 8618460345474418116863766269533760208308757253654 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsNorthOrders.north44_28_30
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsNorthPack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries_Edge28 {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def north43_28_36 : Quote := ⟨43,28,36,1014570924054025472,266339597940207869,712,341,73,67523562036997439488⟩
theorem north43_28_36_ok : Good north43_28_36 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Edge28 (q:=north43_28_36) (h:=665) (by decide +kernel) Acc.RowsNorthOrders.north43_28_36.trialOK_here Acc.RowsNorthOrders.north43_28_36.pricing⟩

def north44_28_30 : Quote := ⟨44,28,30,1291272085159668992,257605658917212721,696,351,70,86701969880810192896⟩
theorem north44_28_30_ok : Good north44_28_30 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Edge28 (q:=north44_28_30) (h:=650) (by decide +kernel) Acc.RowsNorthOrders.north44_28_30.trialOK_here Acc.RowsNorthOrders.north44_28_30.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsNorthPack

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsCredit
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Rows60Rapid Rows60Pack Rows40Pack Rows34Pack RowsLowerPack RowsNorthPack
set_option maxHeartbeats 75000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {s i j : ℕ}

private theorem radius_next_step_Edge28 {r s j : ℕ} (h : ¬radius s j ≤ 25*r) :
    25*(r+1) ≤ radius s j := by
  unfold radius at h ⊢
  omega

private def z28a0x60 : Policy := ⟨60,29,12400,33,1291,1023,693,978⟩
private theorem z28a0x60_facts : Facts z28a0x60 := facts (by decide +kernel)
private theorem z28a0x60_r12725 : Region z28a0x60 north43_28_36 28 12725 13025 62 := by decide +kernel
private theorem z28a0x60_r13050 : Region z28a0x60 north43_28_36 28 13050 13875 62 := by decide +kernel
private theorem z28a0x60_r13900 : Region z28a0x60 north43_28_36 28 13900 15525 62 := by decide +kernel

private theorem z28a0x60_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 60 ≤ i-j) (hD : i-j ≤ 62)
    (_hm : 400*28+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 28 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx13025 : radius s j ≤ 13025
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x60_facts north43_28_36_ok z28a0x60_r12725 hii hi
      hr hx13025
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 60 north43_28_36.m hd (by decide +kernel))
  by_cases hx13875 : radius s j ≤ 13875
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x60_facts north43_28_36_ok z28a0x60_r13050 hii hi
      (radius_next_step_Edge28 (r:=521) hx13025) hx13875
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 60 north43_28_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x60_facts north43_28_36_ok z28a0x60_r13900 hii hi
      (radius_next_step_Edge28 (r:=555) hx13875) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 60 north43_28_36.m hd (by decide +kernel))

private def z28a0x63 : Policy := ⟨63,29,13600,32,1177,1088,768,31510⟩
private theorem z28a0x63_facts : Facts z28a0x63 := facts (by decide +kernel)
private theorem z28a0x63_r12725 : Region z28a0x63 north43_28_36 28 12725 13025 65 := by decide +kernel
private theorem z28a0x63_r13050 : Region z28a0x63 north43_28_36 28 13050 13850 65 := by decide +kernel
private theorem z28a0x63_r13875 : Region z28a0x63 north43_28_36 28 13875 15525 65 := by decide +kernel

private theorem z28a0x63_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 63 ≤ i-j) (hD : i-j ≤ 65)
    (_hm : 400*28+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 28 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx13025 : radius s j ≤ 13025
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x63_facts north43_28_36_ok z28a0x63_r12725 hii hi
      hr hx13025
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 63 north43_28_36.m hd (by decide +kernel))
  by_cases hx13850 : radius s j ≤ 13850
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x63_facts north43_28_36_ok z28a0x63_r13050 hii hi
      (radius_next_step_Edge28 (r:=521) hx13025) hx13850
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 63 north43_28_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x63_facts north43_28_36_ok z28a0x63_r13875 hii hi
      (radius_next_step_Edge28 (r:=554) hx13850) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 63 north43_28_36.m hd (by decide +kernel))

private def z28a0x66 : Policy := ⟨66,29,13600,36,1177,1224,864,28201⟩
private theorem z28a0x66_facts : Facts z28a0x66 := facts (by decide +kernel)
private theorem z28a0x66_r12725 : Region z28a0x66 north43_28_36 28 12725 13100 68 := by decide +kernel
private theorem z28a0x66_r13125 : Region z28a0x66 north43_28_36 28 13125 14075 68 := by decide +kernel
private theorem z28a0x66_r14100 : Region z28a0x66 north43_28_36 28 14100 15525 68 := by decide +kernel

private theorem z28a0x66_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 66 ≤ i-j) (hD : i-j ≤ 68)
    (_hm : 400*28+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 28 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx13100 : radius s j ≤ 13100
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x66_facts north43_28_36_ok z28a0x66_r12725 hii hi
      hr hx13100
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 66 north43_28_36.m hd (by decide +kernel))
  by_cases hx14075 : radius s j ≤ 14075
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x66_facts north43_28_36_ok z28a0x66_r13125 hii hi
      (radius_next_step_Edge28 (r:=524) hx13100) hx14075
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 66 north43_28_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x66_facts north43_28_36_ok z28a0x66_r14100 hii hi
      (radius_next_step_Edge28 (r:=563) hx14075) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 66 north43_28_36.m hd (by decide +kernel))

private def z28a0x69 : Policy := ⟨69,29,12800,44,1250,1408,968,3838⟩
private theorem z28a0x69_facts : Facts z28a0x69 := facts (by decide +kernel)
private theorem z28a0x69_r12725 : Region z28a0x69 north43_28_36 28 12725 13050 71 := by decide +kernel
private theorem z28a0x69_r13075 : Region z28a0x69 north43_28_36 28 13075 13875 71 := by decide +kernel
private theorem z28a0x69_r13900 : Region z28a0x69 north43_28_36 28 13900 15525 71 := by decide +kernel

private theorem z28a0x69_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 69 ≤ i-j) (hD : i-j ≤ 71)
    (_hm : 400*28+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 28 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx13050 : radius s j ≤ 13050
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x69_facts north43_28_36_ok z28a0x69_r12725 hii hi
      hr hx13050
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 69 north43_28_36.m hd (by decide +kernel))
  by_cases hx13875 : radius s j ≤ 13875
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x69_facts north43_28_36_ok z28a0x69_r13075 hii hi
      (radius_next_step_Edge28 (r:=522) hx13050) hx13875
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 69 north43_28_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x69_facts north43_28_36_ok z28a0x69_r13900 hii hi
      (radius_next_step_Edge28 (r:=555) hx13875) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 69 north43_28_36.m hd (by decide +kernel))

private def z28a0x72 : Policy := ⟨72,29,13200,46,1213,1518,1058,10279⟩
private theorem z28a0x72_facts : Facts z28a0x72 := facts (by decide +kernel)
private theorem z28a0x72_r12725 : Region z28a0x72 north43_28_36 28 12725 12950 74 := by decide +kernel
private theorem z28a0x72_r12975 : Region z28a0x72 north43_28_36 28 12975 13500 74 := by decide +kernel
private theorem z28a0x72_r13525 : Region z28a0x72 north43_28_36 28 13525 14750 74 := by decide +kernel
private theorem z28a0x72_r14775 : Region z28a0x72 north43_28_36 28 14775 15525 74 := by decide +kernel

private theorem z28a0x72_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 72 ≤ i-j) (hD : i-j ≤ 74)
    (_hm : 400*28+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 28 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx12950 : radius s j ≤ 12950
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x72_facts north43_28_36_ok z28a0x72_r12725 hii hi
      hr hx12950
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 72 north43_28_36.m hd (by decide +kernel))
  by_cases hx13500 : radius s j ≤ 13500
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x72_facts north43_28_36_ok z28a0x72_r12975 hii hi
      (radius_next_step_Edge28 (r:=518) hx12950) hx13500
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 72 north43_28_36.m hd (by decide +kernel))
  by_cases hx14750 : radius s j ≤ 14750
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x72_facts north43_28_36_ok z28a0x72_r13525 hii hi
      (radius_next_step_Edge28 (r:=540) hx13500) hx14750
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 72 north43_28_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x72_facts north43_28_36_ok z28a0x72_r14775 hii hi
      (radius_next_step_Edge28 (r:=590) hx14750) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 72 north43_28_36.m hd (by decide +kernel))

private def z28a0x75 : Policy := ⟨75,29,13600,48,1177,1632,1152,21024⟩
private theorem z28a0x75_facts : Facts z28a0x75 := facts (by decide +kernel)
private theorem z28a0x75_r12725 : Region z28a0x75 north43_28_36 28 12725 12825 77 := by decide +kernel
private theorem z28a0x75_r12850 : Region z28a0x75 north43_28_36 28 12850 13100 77 := by decide +kernel
private theorem z28a0x75_r13125 : Region z28a0x75 north43_28_36 28 13125 13675 77 := by decide +kernel
private theorem z28a0x75_r13700 : Region z28a0x75 north43_28_36 28 13700 14925 77 := by decide +kernel
private theorem z28a0x75_r14950 : Region z28a0x75 north43_28_36 28 14950 15525 77 := by decide +kernel

private theorem z28a0x75_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 75 ≤ i-j) (hD : i-j ≤ 77)
    (_hm : 400*28+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 28 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx12825 : radius s j ≤ 12825
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x75_facts north43_28_36_ok z28a0x75_r12725 hii hi
      hr hx12825
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 75 north43_28_36.m hd (by decide +kernel))
  by_cases hx13100 : radius s j ≤ 13100
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x75_facts north43_28_36_ok z28a0x75_r12850 hii hi
      (radius_next_step_Edge28 (r:=513) hx12825) hx13100
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 75 north43_28_36.m hd (by decide +kernel))
  by_cases hx13675 : radius s j ≤ 13675
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x75_facts north43_28_36_ok z28a0x75_r13125 hii hi
      (radius_next_step_Edge28 (r:=524) hx13100) hx13675
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 75 north43_28_36.m hd (by decide +kernel))
  by_cases hx14925 : radius s j ≤ 14925
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x75_facts north43_28_36_ok z28a0x75_r13700 hii hi
      (radius_next_step_Edge28 (r:=547) hx13675) hx14925
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 75 north43_28_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x75_facts north43_28_36_ok z28a0x75_r14950 hii hi
      (radius_next_step_Edge28 (r:=597) hx14925) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 75 north43_28_36.m hd (by decide +kernel))

private def z28a0x78 : Policy := ⟨78,29,13600,52,1177,1768,1248,19239⟩
private theorem z28a0x78_facts : Facts z28a0x78 := facts (by decide +kernel)
private theorem z28a0x78_r12725 : Region z28a0x78 north43_28_36 28 12725 12900 79 := by decide +kernel
private theorem z28a0x78_r12925 : Region z28a0x78 north43_28_36 28 12925 13325 79 := by decide +kernel
private theorem z28a0x78_r13350 : Region z28a0x78 north43_28_36 28 13350 14200 79 := by decide +kernel
private theorem z28a0x78_r14225 : Region z28a0x78 north43_28_36 28 14225 15525 79 := by decide +kernel

private theorem z28a0x78_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 78 ≤ i-j) (hD : i-j ≤ 79)
    (_hm : 400*28+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 28 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx12900 : radius s j ≤ 12900
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x78_facts north43_28_36_ok z28a0x78_r12725 hii hi
      hr hx12900
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 78 north43_28_36.m hd (by decide +kernel))
  by_cases hx13325 : radius s j ≤ 13325
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x78_facts north43_28_36_ok z28a0x78_r12925 hii hi
      (radius_next_step_Edge28 (r:=516) hx12900) hx13325
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 78 north43_28_36.m hd (by decide +kernel))
  by_cases hx14200 : radius s j ≤ 14200
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x78_facts north43_28_36_ok z28a0x78_r13350 hii hi
      (radius_next_step_Edge28 (r:=533) hx13325) hx14200
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 78 north43_28_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x78_facts north43_28_36_ok z28a0x78_r14225 hii hi
      (radius_next_step_Edge28 (r:=568) hx14200) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 78 north43_28_36.m hd (by decide +kernel))

private def z28a0x80 : Policy := ⟨80,29,13600,55,1177,1870,1320,18225⟩
private theorem z28a0x80_facts : Facts z28a0x80 := facts (by decide +kernel)
private theorem z28a0x80_r12725 : Region z28a0x80 north44_28_30 28 12725 12925 81 := by decide +kernel
private theorem z28a0x80_r12950 : Region z28a0x80 north44_28_30 28 12950 13475 81 := by decide +kernel
private theorem z28a0x80_r13500 : Region z28a0x80 north44_28_30 28 13500 14825 81 := by decide +kernel
private theorem z28a0x80_r14850 : Region z28a0x80 north44_28_30 28 14850 15525 81 := by decide +kernel

private theorem z28a0x80_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 80 ≤ i-j) (hD : i-j ≤ 81)
    (_hm : 400*28+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 28 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx12925 : radius s j ≤ 12925
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x80_facts north44_28_30_ok z28a0x80_r12725 hii hi
      hr hx12925
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 80 north44_28_30.m hd (by decide +kernel))
  by_cases hx13475 : radius s j ≤ 13475
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x80_facts north44_28_30_ok z28a0x80_r12950 hii hi
      (radius_next_step_Edge28 (r:=517) hx12925) hx13475
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 80 north44_28_30.m hd (by decide +kernel))
  by_cases hx14825 : radius s j ≤ 14825
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x80_facts north44_28_30_ok z28a0x80_r13500 hii hi
      (radius_next_step_Edge28 (r:=539) hx13475) hx14825
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 80 north44_28_30.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x80_facts north44_28_30_ok z28a0x80_r14850 hii hi
      (radius_next_step_Edge28 (r:=593) hx14825) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 80 north44_28_30.m hd (by decide +kernel))

private def z28a0x82 : Policy := ⟨82,29,13600,58,1177,1972,1392,17222⟩
private theorem z28a0x82_facts : Facts z28a0x82 := facts (by decide +kernel)
private theorem z28a0x82_r12725 : Region z28a0x82 north44_28_30 28 12725 12850 83 := by decide +kernel
private theorem z28a0x82_r12875 : Region z28a0x82 north44_28_30 28 12875 13200 83 := by decide +kernel
private theorem z28a0x82_r13225 : Region z28a0x82 north44_28_30 28 13225 14025 83 := by decide +kernel
private theorem z28a0x82_r14050 : Region z28a0x82 north44_28_30 28 14050 15525 83 := by decide +kernel

private theorem z28a0x82_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 82 ≤ i-j) (hD : i-j ≤ 83)
    (_hm : 400*28+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 28 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx12850 : radius s j ≤ 12850
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x82_facts north44_28_30_ok z28a0x82_r12725 hii hi
      hr hx12850
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 82 north44_28_30.m hd (by decide +kernel))
  by_cases hx13200 : radius s j ≤ 13200
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x82_facts north44_28_30_ok z28a0x82_r12875 hii hi
      (radius_next_step_Edge28 (r:=514) hx12850) hx13200
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 82 north44_28_30.m hd (by decide +kernel))
  by_cases hx14025 : radius s j ≤ 14025
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x82_facts north44_28_30_ok z28a0x82_r13225 hii hi
      (radius_next_step_Edge28 (r:=528) hx13200) hx14025
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 82 north44_28_30.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x82_facts north44_28_30_ok z28a0x82_r14050 hii hi
      (radius_next_step_Edge28 (r:=561) hx14025) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 82 north44_28_30.m hd (by decide +kernel))

private def z28a0x84 : Policy := ⟨84,29,14000,58,1143,2030,1450,31025⟩
private theorem z28a0x84_facts : Facts z28a0x84 := facts (by decide +kernel)
private theorem z28a0x84_r12725 : Region z28a0x84 north44_28_30 28 12725 12750 85 := by decide +kernel
private theorem z28a0x84_r12775 : Region z28a0x84 north44_28_30 28 12775 12850 85 := by decide +kernel
private theorem z28a0x84_r12875 : Region z28a0x84 north44_28_30 28 12875 13100 85 := by decide +kernel
private theorem z28a0x84_r13125 : Region z28a0x84 north44_28_30 28 13125 13650 85 := by decide +kernel
private theorem z28a0x84_r13675 : Region z28a0x84 north44_28_30 28 13675 14900 85 := by decide +kernel
private theorem z28a0x84_r14925 : Region z28a0x84 north44_28_30 28 14925 15525 85 := by decide +kernel

private theorem z28a0x84_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 84 ≤ i-j) (hD : i-j ≤ 85)
    (_hm : 400*28+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 28 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx12750 : radius s j ≤ 12750
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x84_facts north44_28_30_ok z28a0x84_r12725 hii hi
      hr hx12750
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 84 north44_28_30.m hd (by decide +kernel))
  by_cases hx12850 : radius s j ≤ 12850
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x84_facts north44_28_30_ok z28a0x84_r12775 hii hi
      (radius_next_step_Edge28 (r:=510) hx12750) hx12850
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 84 north44_28_30.m hd (by decide +kernel))
  by_cases hx13100 : radius s j ≤ 13100
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x84_facts north44_28_30_ok z28a0x84_r12875 hii hi
      (radius_next_step_Edge28 (r:=514) hx12850) hx13100
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 84 north44_28_30.m hd (by decide +kernel))
  by_cases hx13650 : radius s j ≤ 13650
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x84_facts north44_28_30_ok z28a0x84_r13125 hii hi
      (radius_next_step_Edge28 (r:=524) hx13100) hx13650
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 84 north44_28_30.m hd (by decide +kernel))
  by_cases hx14900 : radius s j ≤ 14900
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x84_facts north44_28_30_ok z28a0x84_r13675 hii hi
      (radius_next_step_Edge28 (r:=546) hx13650) hx14900
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 84 north44_28_30.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x84_facts north44_28_30_ok z28a0x84_r14925 hii hi
      (radius_next_step_Edge28 (r:=596) hx14900) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 84 north44_28_30.m hd (by decide +kernel))

private def z28a0x86 : Policy := ⟨86,29,14400,58,1112,2088,1508,50294⟩
private theorem z28a0x86_facts : Facts z28a0x86 := facts (by decide +kernel)
private theorem z28a0x86_r12750 : Region z28a0x86 north44_28_30 28 12750 12950 86 := by decide +kernel
private theorem z28a0x86_r12975 : Region z28a0x86 north44_28_30 28 12975 13450 86 := by decide +kernel
private theorem z28a0x86_r13475 : Region z28a0x86 north44_28_30 28 13475 14600 86 := by decide +kernel
private theorem z28a0x86_r14625 : Region z28a0x86 north44_28_30 28 14625 15525 86 := by decide +kernel

private theorem z28a0x86_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 86 ≤ i-j) (hD : i-j ≤ 86)
    (_hm : 400*28+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 28 6400) : False := by
  have hj' : 110 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12750 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx12950 : radius s j ≤ 12950
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x86_facts north44_28_30_ok z28a0x86_r12750 hii hi
      hr hx12950
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 86 north44_28_30.m hd (by decide +kernel))
  by_cases hx13450 : radius s j ≤ 13450
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x86_facts north44_28_30_ok z28a0x86_r12975 hii hi
      (radius_next_step_Edge28 (r:=518) hx12950) hx13450
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 86 north44_28_30.m hd (by decide +kernel))
  by_cases hx14600 : radius s j ≤ 14600
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x86_facts north44_28_30_ok z28a0x86_r13475 hii hi
      (radius_next_step_Edge28 (r:=538) hx13450) hx14600
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 86 north44_28_30.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x86_facts north44_28_30_ok z28a0x86_r14625 hii hi
      (radius_next_step_Edge28 (r:=584) hx14600) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 86 north44_28_30.m hd (by decide +kernel))

private def z28a0x87 : Policy := ⟨87,29,14000,62,1143,2170,1550,28662⟩
private theorem z28a0x87_facts : Facts z28a0x87 := facts (by decide +kernel)
private theorem z28a0x87_r12775 : Region z28a0x87 north44_28_30 28 12775 12875 87 := by decide +kernel
private theorem z28a0x87_r12900 : Region z28a0x87 north44_28_30 28 12900 13175 87 := by decide +kernel
private theorem z28a0x87_r13200 : Region z28a0x87 north44_28_30 28 13200 13825 87 := by decide +kernel
private theorem z28a0x87_r13850 : Region z28a0x87 north44_28_30 28 13850 15275 87 := by decide +kernel
private theorem z28a0x87_r15300 : Region z28a0x87 north44_28_30 28 15300 15525 87 := by decide +kernel

private theorem z28a0x87_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 87 ≤ i-j) (hD : i-j ≤ 87)
    (_hm : 400*28+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 28 6400) : False := by
  have hj' : 111 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 111 by omega) (show j+1 ≤ 111 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12775 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx12875 : radius s j ≤ 12875
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x87_facts north44_28_30_ok z28a0x87_r12775 hii hi
      hr hx12875
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 87 north44_28_30.m hd (by decide +kernel))
  by_cases hx13175 : radius s j ≤ 13175
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x87_facts north44_28_30_ok z28a0x87_r12900 hii hi
      (radius_next_step_Edge28 (r:=515) hx12875) hx13175
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 87 north44_28_30.m hd (by decide +kernel))
  by_cases hx13825 : radius s j ≤ 13825
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x87_facts north44_28_30_ok z28a0x87_r13200 hii hi
      (radius_next_step_Edge28 (r:=527) hx13175) hx13825
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 87 north44_28_30.m hd (by decide +kernel))
  by_cases hx15275 : radius s j ≤ 15275
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x87_facts north44_28_30_ok z28a0x87_r13850 hii hi
      (radius_next_step_Edge28 (r:=553) hx13825) hx15275
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 87 north44_28_30.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x87_facts north44_28_30_ok z28a0x87_r15300 hii hi
      (radius_next_step_Edge28 (r:=611) hx15275) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 87 north44_28_30.m hd (by decide +kernel))

private def z28a0x88 : Policy := ⟨88,29,14800,58,1082,2146,1566,75680⟩
private theorem z28a0x88_facts : Facts z28a0x88 := facts (by decide +kernel)
private theorem z28a0x88_r12800 : Region z28a0x88 trial45_28_29 28 12800 13650 89 := by decide +kernel
private theorem z28a0x88_r13675 : Region z28a0x88 trial45_28_29 28 13675 15525 89 := by decide +kernel

private theorem z28a0x88_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 88 ≤ i-j) (hD : i-j ≤ 89)
    (_hm : 400*28+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 28 6400) : False := by
  have hj' : 112 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 112 by omega) (show j+1 ≤ 112 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12800 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx13650 : radius s j ≤ 13650
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x88_facts trial45_28_29_ok z28a0x88_r12800 hii hi
      hr hx13650
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 88 trial45_28_29.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x88_facts trial45_28_29_ok z28a0x88_r13675 hii hi
      (radius_next_step_Edge28 (r:=546) hx13650) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 88 trial45_28_29.m hd (by decide +kernel))

private def z28a0x90 : Policy := ⟨90,29,15200,58,1053,2204,1624,107916⟩
private theorem z28a0x90_facts : Facts z28a0x90 := facts (by decide +kernel)
private theorem z28a0x90_r12825 : Region z28a0x90 trial46_28_29 28 12825 13550 94 := by decide +kernel
private theorem z28a0x90_r13575 : Region z28a0x90 trial46_28_29 28 13575 15275 94 := by decide +kernel
private theorem z28a0x90_r15300 : Region z28a0x90 trial46_28_29 28 15300 15525 94 := by decide +kernel

private theorem z28a0x90_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 90 ≤ i-j) (hD : i-j ≤ 94)
    (_hm : 400*28+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 28 6400) : False := by
  have hj' : 113 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 113 by omega) (show j+1 ≤ 113 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12825 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx13550 : radius s j ≤ 13550
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x90_facts trial46_28_29_ok z28a0x90_r12825 hii hi
      hr hx13550
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 90 trial46_28_29.m hd (by decide +kernel))
  by_cases hx15275 : radius s j ≤ 15275
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x90_facts trial46_28_29_ok z28a0x90_r13575 hii hi
      (radius_next_step_Edge28 (r:=542) hx13550) hx15275
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 90 trial46_28_29.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x90_facts trial46_28_29_ok z28a0x90_r15300 hii hi
      (radius_next_step_Edge28 (r:=611) hx15275) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 90 trial46_28_29.m hd (by decide +kernel))

private def z28a0x95 : Policy := ⟨95,29,15200,64,1053,2432,1792,94937⟩
private theorem z28a0x95_facts : Facts z28a0x95 := facts (by decide +kernel)
private theorem z28a0x95_r12925 : Region z28a0x95 lower48_28 28 12925 13950 99 := by decide +kernel
private theorem z28a0x95_r13975 : Region z28a0x95 lower48_28 28 13975 15525 99 := by decide +kernel

private theorem z28a0x95_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 95 ≤ i-j) (hD : i-j ≤ 99)
    (_hm : 400*28+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 28 6400) : False := by
  have hj' : 117 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 117 by omega) (show j+1 ≤ 117 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12925 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx13950 : radius s j ≤ 13950
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x95_facts lower48_28_ok z28a0x95_r12925 hii hi
      hr hx13950
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 95 lower48_28.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x95_facts lower48_28_ok z28a0x95_r13975 hii hi
      (radius_next_step_Edge28 (r:=558) hx13950) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 95 lower48_28.m hd (by decide +kernel))

private def z28a0x100 : Policy := ⟨100,29,16400,62,976,2542,1922,226052⟩
private theorem z28a0x100_facts : Facts z28a0x100 := facts (by decide +kernel)
private theorem z28a0x100_r13025 : Region z28a0x100 brief50_28_28 28 13025 14975 108 := by decide +kernel
private theorem z28a0x100_r15000 : Region z28a0x100 brief50_28_28 28 15000 15525 108 := by decide +kernel

private theorem z28a0x100_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 100 ≤ i-j) (hD : i-j ≤ 108)
    (_hm : 400*28+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 28 6400) : False := by
  have hj' : 121 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 121 by omega) (show j+1 ≤ 121 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13025 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx14975 : radius s j ≤ 14975
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x100_facts brief50_28_28_ok z28a0x100_r13025 hii hi
      hr hx14975
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 100 brief50_28_28.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x100_facts brief50_28_28_ok z28a0x100_r15000 hii hi
      (radius_next_step_Edge28 (r:=599) hx14975) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 100 brief50_28_28.m hd (by decide +kernel))

private def z28a0x109 : Policy := ⟨109,29,16800,67,953,2814,2144,240896⟩
private theorem z28a0x109_facts : Facts z28a0x109 := facts (by decide +kernel)
private theorem z28a0x109_r13225 : Region z28a0x109 high990 28 13225 14350 123 := by decide +kernel
private theorem z28a0x109_r14375 : Region z28a0x109 high990 28 14375 15525 123 := by decide +kernel

private theorem z28a0x109_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 109 ≤ i-j) (hD : i-j ≤ 123)
    (_hm : 400*28+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 28 6400) : False := by
  have hj' : 129 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 129 by omega) (show j+1 ≤ 129 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13225 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx14350 : radius s j ≤ 14350
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x109_facts high990_ok z28a0x109_r13225 hii hi
      hr hx14350
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 109 high990.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x109_facts high990_ok z28a0x109_r14375 hii hi
      (radius_next_step_Edge28 (r:=574) hx14350) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 109 high990.m hd (by decide +kernel))

private def z28a0x124 : Policy := ⟨124,29,18000,72,889,3240,2520,357454⟩
private theorem z28a0x124_facts : Facts z28a0x124 := facts (by decide +kernel)
private theorem z28a0x124_r13550 : Region z28a0x124 lower60_30 28 13550 14275 145 := by decide +kernel
private theorem z28a0x124_r14300 : Region z28a0x124 lower60_30 28 14300 15525 145 := by decide +kernel

private theorem z28a0x124_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 124 ≤ i-j) (hD : i-j ≤ 145)
    (_hm : 400*28+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 28 6400) : False := by
  have hj' : 142 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 142 by omega) (show j+1 ≤ 142 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13550 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx14275 : radius s j ≤ 14275
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x124_facts lower60_30_ok z28a0x124_r13550 hii hi
      hr hx14275
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 124 lower60_30.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x124_facts lower60_30_ok z28a0x124_r14300 hii hi
      (radius_next_step_Edge28 (r:=571) hx14275) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 124 lower60_30.m hd (by decide +kernel))

private def z28a0x146 : Policy := ⟨146,29,18800,83,852,3901,3071,359198⟩
private theorem z28a0x146_facts : Facts z28a0x146 := facts (by decide +kernel)
private theorem z28a0x146_r14025 : Region z28a0x146 high709 28 14025 15525 165 := by decide +kernel

private theorem z28a0x146_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 146 ≤ i-j) (hD : i-j ≤ 165)
    (_hm : 400*28+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 28 6400) : False := by
  have hj' : 161 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 161 by omega) (show j+1 ≤ 161 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 14025 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a0x146_facts high709_ok z28a0x146_r14025 hii hi
      hr hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 146 high709.m hd (by decide +kernel))

theorem zone28x0 (hp : p.σ=5) (hs : 0 ≤ s) (hS : s < 5)
    (hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 60 ≤ i-j) (hD : i-j ≤ 165)
    (hm : 400*28+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 28 6400) : False := by
  by_cases h62 : i-j ≤ 62
  · exact z28a0x60_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h65 : i-j ≤ 65
  · exact z28a0x63_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h68 : i-j ≤ 68
  · exact z28a0x66_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h71 : i-j ≤ 71
  · exact z28a0x69_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h74 : i-j ≤ 74
  · exact z28a0x72_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h77 : i-j ≤ 77
  · exact z28a0x75_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h79 : i-j ≤ 79
  · exact z28a0x78_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h81 : i-j ≤ 81
  · exact z28a0x80_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h83 : i-j ≤ 83
  · exact z28a0x82_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h85 : i-j ≤ 85
  · exact z28a0x84_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h86 : i-j ≤ 86
  · exact z28a0x86_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h87 : i-j ≤ 87
  · exact z28a0x87_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h89 : i-j ≤ 89
  · exact z28a0x88_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h94 : i-j ≤ 94
  · exact z28a0x90_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h99 : i-j ≤ 99
  · exact z28a0x95_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h108 : i-j ≤ 108
  · exact z28a0x100_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h123 : i-j ≤ 123
  · exact z28a0x109_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h145 : i-j ≤ 145
  · exact z28a0x124_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  exact z28a0x146_reject hp hs hS hj hJ (by omega) (by omega) hm hn


private def z28a5x60 : Policy := ⟨60,29,12400,33,1291,1023,693,978⟩
private theorem z28a5x60_facts : Facts z28a5x60 := facts (by decide +kernel)
private theorem z28a5x60_r13975 : Region z28a5x60 north43_28_36 28 13975 15250 65 := by decide +kernel
private theorem z28a5x60_r15275 : Region z28a5x60 north43_28_36 28 15275 17275 65 := by decide +kernel

private theorem z28a5x60_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 60 ≤ i-j) (hD : i-j ≤ 65)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 28 8800) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13975 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx15250 : radius s j ≤ 15250
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x60_facts north43_28_36_ok z28a5x60_r13975 hii hi
      hr hx15250
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 60 north43_28_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x60_facts north43_28_36_ok z28a5x60_r15275 hii hi
      (radius_next_step_Edge28 (r:=610) hx15250) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 60 north43_28_36.m hd (by decide +kernel))

private def z28a5x66 : Policy := ⟨66,29,13600,36,1177,1224,864,28201⟩
private theorem z28a5x66_facts : Facts z28a5x66 := facts (by decide +kernel)
private theorem z28a5x66_r13975 : Region z28a5x66 north43_28_36 28 13975 14375 73 := by decide +kernel
private theorem z28a5x66_r14400 : Region z28a5x66 north43_28_36 28 14400 15350 73 := by decide +kernel
private theorem z28a5x66_r15375 : Region z28a5x66 north43_28_36 28 15375 17275 73 := by decide +kernel

private theorem z28a5x66_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 66 ≤ i-j) (hD : i-j ≤ 73)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 28 8800) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13975 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx14375 : radius s j ≤ 14375
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x66_facts north43_28_36_ok z28a5x66_r13975 hii hi
      hr hx14375
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 66 north43_28_36.m hd (by decide +kernel))
  by_cases hx15350 : radius s j ≤ 15350
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x66_facts north43_28_36_ok z28a5x66_r14400 hii hi
      (radius_next_step_Edge28 (r:=575) hx14375) hx15350
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 66 north43_28_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x66_facts north43_28_36_ok z28a5x66_r15375 hii hi
      (radius_next_step_Edge28 (r:=614) hx15350) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 66 north43_28_36.m hd (by decide +kernel))

private def z28a5x74 : Policy := ⟨74,29,13200,49,1213,1617,1127,9692⟩
private theorem z28a5x74_facts : Facts z28a5x74 := facts (by decide +kernel)
private theorem z28a5x74_r13975 : Region z28a5x74 north43_28_36 28 13975 14525 79 := by decide +kernel
private theorem z28a5x74_r14550 : Region z28a5x74 north43_28_36 28 14550 15700 79 := by decide +kernel
private theorem z28a5x74_r15725 : Region z28a5x74 north43_28_36 28 15725 17275 79 := by decide +kernel

private theorem z28a5x74_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 74 ≤ i-j) (hD : i-j ≤ 79)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 28 8800) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13975 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx14525 : radius s j ≤ 14525
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x74_facts north43_28_36_ok z28a5x74_r13975 hii hi
      hr hx14525
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 74 north43_28_36.m hd (by decide +kernel))
  by_cases hx15700 : radius s j ≤ 15700
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x74_facts north43_28_36_ok z28a5x74_r14550 hii hi
      (radius_next_step_Edge28 (r:=581) hx14525) hx15700
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 74 north43_28_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x74_facts north43_28_36_ok z28a5x74_r15725 hii hi
      (radius_next_step_Edge28 (r:=628) hx15700) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 74 north43_28_36.m hd (by decide +kernel))

private def z28a5x80 : Policy := ⟨80,29,13600,55,1177,1870,1320,18225⟩
private theorem z28a5x80_facts : Facts z28a5x80 := facts (by decide +kernel)
private theorem z28a5x80_r13975 : Region z28a5x80 north44_28_30 28 13975 15275 83 := by decide +kernel
private theorem z28a5x80_r15300 : Region z28a5x80 north44_28_30 28 15300 17275 83 := by decide +kernel

private theorem z28a5x80_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 80 ≤ i-j) (hD : i-j ≤ 83)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 28 8800) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13975 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx15275 : radius s j ≤ 15275
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x80_facts north44_28_30_ok z28a5x80_r13975 hii hi
      hr hx15275
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 80 north44_28_30.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x80_facts north44_28_30_ok z28a5x80_r15300 hii hi
      (radius_next_step_Edge28 (r:=611) hx15275) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 80 north44_28_30.m hd (by decide +kernel))

private def z28a5x84 : Policy := ⟨84,29,14000,58,1143,2030,1450,31025⟩
private theorem z28a5x84_facts : Facts z28a5x84 := facts (by decide +kernel)
private theorem z28a5x84_r13975 : Region z28a5x84 north44_28_30 28 13975 14525 88 := by decide +kernel
private theorem z28a5x84_r14550 : Region z28a5x84 north44_28_30 28 14550 15775 88 := by decide +kernel
private theorem z28a5x84_r15800 : Region z28a5x84 north44_28_30 28 15800 17275 88 := by decide +kernel

private theorem z28a5x84_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 84 ≤ i-j) (hD : i-j ≤ 88)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 28 8800) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13975 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx14525 : radius s j ≤ 14525
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x84_facts north44_28_30_ok z28a5x84_r13975 hii hi
      hr hx14525
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 84 north44_28_30.m hd (by decide +kernel))
  by_cases hx15775 : radius s j ≤ 15775
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x84_facts north44_28_30_ok z28a5x84_r14550 hii hi
      (radius_next_step_Edge28 (r:=581) hx14525) hx15775
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 84 north44_28_30.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x84_facts north44_28_30_ok z28a5x84_r15800 hii hi
      (radius_next_step_Edge28 (r:=631) hx15775) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 84 north44_28_30.m hd (by decide +kernel))

private def z28a5x89 : Policy := ⟨89,29,14400,62,1112,2232,1612,46502⟩
private theorem z28a5x89_facts : Facts z28a5x89 := facts (by decide +kernel)
private theorem z28a5x89_r13975 : Region z28a5x89 north44_28_30 28 13975 14225 92 := by decide +kernel
private theorem z28a5x89_r14250 : Region z28a5x89 north44_28_30 28 14250 14750 92 := by decide +kernel
private theorem z28a5x89_r14775 : Region z28a5x89 north44_28_30 28 14775 15800 92 := by decide +kernel
private theorem z28a5x89_r15825 : Region z28a5x89 north44_28_30 28 15825 17275 92 := by decide +kernel

private theorem z28a5x89_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 89 ≤ i-j) (hD : i-j ≤ 92)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 28 8800) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13975 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx14225 : radius s j ≤ 14225
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x89_facts north44_28_30_ok z28a5x89_r13975 hii hi
      hr hx14225
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 89 north44_28_30.m hd (by decide +kernel))
  by_cases hx14750 : radius s j ≤ 14750
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x89_facts north44_28_30_ok z28a5x89_r14250 hii hi
      (radius_next_step_Edge28 (r:=569) hx14225) hx14750
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 89 north44_28_30.m hd (by decide +kernel))
  by_cases hx15800 : radius s j ≤ 15800
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x89_facts north44_28_30_ok z28a5x89_r14775 hii hi
      (radius_next_step_Edge28 (r:=590) hx14750) hx15800
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 89 north44_28_30.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x89_facts north44_28_30_ok z28a5x89_r15825 hii hi
      (radius_next_step_Edge28 (r:=632) hx15800) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 89 north44_28_30.m hd (by decide +kernel))

private def z28a5x93 : Policy := ⟨93,29,15200,62,1053,2356,1736,99816⟩
private theorem z28a5x93_facts : Facts z28a5x93 := facts (by decide +kernel)
private theorem z28a5x93_r13975 : Region z28a5x93 trial45_28_29 28 13975 15350 95 := by decide +kernel
private theorem z28a5x93_r15375 : Region z28a5x93 trial45_28_29 28 15375 17275 95 := by decide +kernel

private theorem z28a5x93_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 93 ≤ i-j) (hD : i-j ≤ 95)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 28 8800) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13975 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx15350 : radius s j ≤ 15350
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x93_facts trial45_28_29_ok z28a5x93_r13975 hii hi
      hr hx15350
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 93 trial45_28_29.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x93_facts trial45_28_29_ok z28a5x93_r15375 hii hi
      (radius_next_step_Edge28 (r:=614) hx15350) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 93 trial45_28_29.m hd (by decide +kernel))

private def z28a5x96 : Policy := ⟨96,29,15200,65,1053,2470,1820,92611⟩
private theorem z28a5x96_facts : Facts z28a5x96 := facts (by decide +kernel)
private theorem z28a5x96_r13975 : Region z28a5x96 trial46_28_29 28 13975 15525 99 := by decide +kernel
private theorem z28a5x96_r15550 : Region z28a5x96 trial46_28_29 28 15550 17275 99 := by decide +kernel

private theorem z28a5x96_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 96 ≤ i-j) (hD : i-j ≤ 99)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 28 8800) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13975 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx15525 : radius s j ≤ 15525
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x96_facts trial46_28_29_ok z28a5x96_r13975 hii hi
      hr hx15525
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 96 trial46_28_29.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x96_facts trial46_28_29_ok z28a5x96_r15550 hii hi
      (radius_next_step_Edge28 (r:=621) hx15525) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 96 trial46_28_29.m hd (by decide +kernel))

private def z28a5x100 : Policy := ⟨100,29,16000,64,1000,2560,1920,167353⟩
private theorem z28a5x100_facts : Facts z28a5x100 := facts (by decide +kernel)
private theorem z28a5x100_r14025 : Region z28a5x100 lower48_28 28 14025 15150 107 := by decide +kernel
private theorem z28a5x100_r15175 : Region z28a5x100 lower48_28 28 15175 17275 107 := by decide +kernel

private theorem z28a5x100_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 100 ≤ i-j) (hD : i-j ≤ 107)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 28 8800) : False := by
  have hj' : 111 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 111 by omega) (show j+1 ≤ 111 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 14025 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx15150 : radius s j ≤ 15150
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x100_facts lower48_28_ok z28a5x100_r14025 hii hi
      hr hx15150
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 100 lower48_28.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x100_facts lower48_28_ok z28a5x100_r15175 hii hi
      (radius_next_step_Edge28 (r:=606) hx15150) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 100 lower48_28.m hd (by decide +kernel))

private def z28a5x108 : Policy := ⟨108,29,16800,66,953,2772,2112,246358⟩
private theorem z28a5x108_facts : Facts z28a5x108 := facts (by decide +kernel)
private theorem z28a5x108_r14200 : Region z28a5x108 lower51_29 28 14200 17275 114 := by decide +kernel

private theorem z28a5x108_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 108 ≤ i-j) (hD : i-j ≤ 114)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 28 8800) : False := by
  have hj' : 118 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 118 by omega) (show j+1 ≤ 118 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 14200 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x108_facts lower51_29_ok z28a5x108_r14200 hii hi
      hr hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 108 lower51_29.m hd (by decide +kernel))

private def z28a5x115 : Policy := ⟨115,29,16400,74,976,3034,2294,161393⟩
private theorem z28a5x115_facts : Facts z28a5x115 := facts (by decide +kernel)
private theorem z28a5x115_r14375 : Region z28a5x115 high990 28 14375 17275 127 := by decide +kernel

private theorem z28a5x115_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 115 ≤ i-j) (hD : i-j ≤ 127)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 28 8800) : False := by
  have hj' : 125 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 125 by omega) (show j+1 ≤ 125 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 14375 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x115_facts high990_ok z28a5x115_r14375 hii hi
      hr hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 115 high990.m hd (by decide +kernel))

private def z28a5x128 : Policy := ⟨128,29,18000,75,889,3375,2625,330852⟩
private theorem z28a5x128_facts : Facts z28a5x128 := facts (by decide +kernel)
private theorem z28a5x128_r14675 : Region z28a5x128 lower60_30 28 14675 15725 149 := by decide +kernel
private theorem z28a5x128_r15750 : Region z28a5x128 lower60_30 28 15750 17275 149 := by decide +kernel

private theorem z28a5x128_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 128 ≤ i-j) (hD : i-j ≤ 149)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 28 8800) : False := by
  have hj' : 137 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 137 by omega) (show j+1 ≤ 137 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 14675 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx15725 : radius s j ≤ 15725
  · exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x128_facts lower60_30_ok z28a5x128_r14675 hii hi
      hr hx15725
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 128 lower60_30.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x128_facts lower60_30_ok z28a5x128_r15750 hii hi
      (radius_next_step_Edge28 (r:=629) hx15725) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 128 lower60_30.m hd (by decide +kernel))

private def z28a5x150 : Policy := ⟨150,29,18400,88,870,4048,3168,278898⟩
private theorem z28a5x150_facts : Facts z28a5x150 := facts (by decide +kernel)
private theorem z28a5x150_r15175 : Region z28a5x150 high709 28 15175 17275 165 := by decide +kernel

private theorem z28a5x150_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 150 ≤ i-j) (hD : i-j ≤ 165)
    (_hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 28 8800) : False := by
  have hj' : 157 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 157 by omega) (show j+1 ≤ 157 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15175 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  exact reject (s:=s) (i:=i) (j:=j) (k:=28) hp z28a5x150_facts high709_ok z28a5x150_r15175 hii hi
      hr hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 150 high709.m hd (by decide +kernel))

theorem zone28x5 (hp : p.σ=5) (hs : 5 ≤ s) (hS : s < 12)
    (hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 60 ≤ i-j) (hD : i-j ≤ 165)
    (hm : 400*28+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 28 8800) : False := by
  by_cases h65 : i-j ≤ 65
  · exact z28a5x60_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h73 : i-j ≤ 73
  · exact z28a5x66_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h79 : i-j ≤ 79
  · exact z28a5x74_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h83 : i-j ≤ 83
  · exact z28a5x80_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h88 : i-j ≤ 88
  · exact z28a5x84_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h92 : i-j ≤ 92
  · exact z28a5x89_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h95 : i-j ≤ 95
  · exact z28a5x93_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h99 : i-j ≤ 99
  · exact z28a5x96_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h107 : i-j ≤ 107
  · exact z28a5x100_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h114 : i-j ≤ 114
  · exact z28a5x108_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h127 : i-j ≤ 127
  · exact z28a5x115_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h149 : i-j ≤ 149
  · exact z28a5x128_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  exact z28a5x150_reject hp hs hS hj hJ (by omega) (by omega) hm hn

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsCredit
end

/- Edge27 -/
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsNorthOrders.north44_27_36
private theorem trial0 : blockTotal (blockTerm 44 62644544853529616384 660) 132 = 2617517858639610307122220402517 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 44 62644544853529616384 660) (132+x)) 132 = 41952180500302310486658502458177 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 44 62644544853529616384 660) (264+x)) 132 = 434669853126380893109039664505890 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 44 62644544853529616384 660) (396+x)) 132 = 2455812552810489603938773763461622 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 44 62644544853529616384 660) (528+x)) 132 = 2694768024032155924609649442135399 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 44 991512493961888512 36 706 (fun _ => (660,62644544853529616384))) (0+x)) 100 = 54342401381755823130438001938304837222114240407903133150722 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 36 706 (fun _ => (660,62644544853529616384))) (0+x)) (100+x)) 100 = 790336413422048369258833010060334029274400319073643911969583 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 36 706 (fun _ => (660,62644544853529616384))) (0+x)) (200+x)) 100 = 9145492417210653673191344034120540915095286311808916608330905 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 36 706 (fun _ => (660,62644544853529616384))) (0+x)) (300+x)) 100 = 85295065682486040004507486108540445964771962054088460882391543 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 36 706 (fun _ => (660,62644544853529616384))) (0+x)) (400+x)) 100 = 657959539741334527429100457903880953806382664771801721244084694 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 44 991512493961888512 36 706 (fun _ => (660,62644544853529616384))) (500+x)) 100 = 4472459039743081315981112667410525979502802377516331699529527456 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 36 706 (fun _ => (660,62644544853529616384))) (500+x)) (100+x)) 100 = 34521511762019775175276140573163738363498280190535546622103424736 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 36 706 (fun _ => (660,62644544853529616384))) (500+x)) (200+x)) 100 = 52548373683533147576467512208297077744307657182069033530578108875 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 36 706 (fun _ => (660,62644544853529616384))) (500+x)) (300+x)) 100 = 9936712202769960958182144798195497456496215731485689254727378979 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 36 706 (fun _ => (660,62644544853529616384))) (500+x)) (400+x)) 100 = 1449340952877755457982918912716296502607544001859267330675308420 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 44 991512493961888512 36 706 (fun _ => (660,62644544853529616384))) (1000+x)) 100 = 166969025077607075826808569929992469983139657695450062576374874 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 36 706 (fun _ => (660,62644544853529616384))) (1000+x)) (100+x)) 100 = 15102176685314996009305977607770087999358481190417341526660774 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 36 706 (fun _ => (660,62644544853529616384))) (1000+x)) (200+x)) 100 = 1068309494931842140015732026159183154439559972860932437814236 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 36 706 (fun _ => (660,62644544853529616384))) (1000+x)) (300+x)) 100 = 59071735032820438590765984886865767206086592280925069484931 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 36 706 (fun _ => (660,62644544853529616384))) (1000+x)) (400+x)) 100 = 2552587199453678701111062261898389654217186632414584682739 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 44 991512493961888512 36 706 (fun _ => (660,62644544853529616384))) (1500+x)) 100 = 86180832977785614553763186202967324332504666612893515258 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 36 706 (fun _ => (660,62644544853529616384))) (1500+x)) (100+x)) 100 = 2272926149056384825681216374944051358096024966465242407 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 36 706 (fun _ => (660,62644544853529616384))) (1500+x)) (200+x)) 100 = 46819086605067275544403296675924946119097101649170032 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 36 706 (fun _ => (660,62644544853529616384))) (1500+x)) (300+x)) 100 = 753087432969666737405161910667125698960721198954851 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 36 706 (fun _ => (660,62644544853529616384))) (1500+x)) (400+x)) 100 = 9457544116813448803072826625500672616771071050767 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsNorthOrders.north44_27_36
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsNorthOrders.north43_27_36
private theorem trial0 : blockTotal (blockTerm 43 70985569093854257152 660) 132 = 2499873240556001057969221000480 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 43 70985569093854257152 660) (132+x)) 132 = 40064119331825504576142211989843 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 43 70985569093854257152 660) (264+x)) 132 = 415025510433711606924939412287414 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 43 70985569093854257152 660) (396+x)) 132 = 2364391565644006615688914495478508 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 43 70985569093854257152 660) (528+x)) 132 = 2788831310900976074434789974281283 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 43 991512493961888512 36 707 (fun _ => (660,70985569093854257152))) (0+x)) 100 = 54342401381755823130438001938304837222114240407903133150722 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 43 991512493961888512 36 707 (fun _ => (660,70985569093854257152))) (0+x)) (100+x)) 100 = 790336413422048369258833010060334029274400319073643911969583 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 43 991512493961888512 36 707 (fun _ => (660,70985569093854257152))) (0+x)) (200+x)) 100 = 9145492417210653673191344034120540915095286311808916608330905 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 43 991512493961888512 36 707 (fun _ => (660,70985569093854257152))) (0+x)) (300+x)) 100 = 85295065682486040004507486108540445964771962054088460882391543 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 43 991512493961888512 36 707 (fun _ => (660,70985569093854257152))) (0+x)) (400+x)) 100 = 657959539741334527429100457903880953806382664771801721244084694 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 43 991512493961888512 36 707 (fun _ => (660,70985569093854257152))) (500+x)) 100 = 4472459039743081315981112667410525979502802377516331699529527456 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 43 991512493961888512 36 707 (fun _ => (660,70985569093854257152))) (500+x)) (100+x)) 100 = 34521511762019775175276140573163738363498280190535546622103424736 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 43 991512493961888512 36 707 (fun _ => (660,70985569093854257152))) (500+x)) (200+x)) 100 = 59948925658970763579948640227887473660498279142068722066369326578 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 43 991512493961888512 36 707 (fun _ => (660,70985569093854257152))) (500+x)) (300+x)) 100 = 12073857302662610099696519364816948314468871837988950151699074925 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 43 991512493961888512 36 707 (fun _ => (660,70985569093854257152))) (500+x)) (400+x)) 100 = 1845823963455013608339856809763103899276317439684764188208543217 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 43 991512493961888512 36 707 (fun _ => (660,70985569093854257152))) (1000+x)) 100 = 223210857849607379845861839525745168265194339052801224729584225 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 43 991512493961888512 36 707 (fun _ => (660,70985569093854257152))) (1000+x)) (100+x)) 100 = 21204729579998687375166910402073469014593715946898985400630126 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 43 991512493961888512 36 707 (fun _ => (660,70985569093854257152))) (1000+x)) (200+x)) 100 = 1575686299628364208324078861762342729244053307655899927027243 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 43 991512493961888512 36 707 (fun _ => (660,70985569093854257152))) (1000+x)) (300+x)) 100 = 91528723745721194236319125226322851914767751603103682131373 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 43 991512493961888512 36 707 (fun _ => (660,70985569093854257152))) (1000+x)) (400+x)) 100 = 4155104554715815005490878392559794850291922096317747897305 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 43 991512493961888512 36 707 (fun _ => (660,70985569093854257152))) (1500+x)) 100 = 147384931043291824096694497045817038247423086613532124635 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 43 991512493961888512 36 707 (fun _ => (660,70985569093854257152))) (1500+x)) (100+x)) 100 = 4083997244105653220090919813965804829529528757958685188 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 43 991512493961888512 36 707 (fun _ => (660,70985569093854257152))) (1500+x)) (200+x)) 100 = 88388715489027651369736014698418309471634327918584060 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 43 991512493961888512 36 707 (fun _ => (660,70985569093854257152))) (1500+x)) (300+x)) 100 = 1493854804168595085286398789039209751002705058236936 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 43 991512493961888512 36 707 (fun _ => (660,70985569093854257152))) (1500+x)) (400+x)) 100 = 19712650323708890227252951331545101877949457295588 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsNorthOrders.north43_27_36
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsNorthOrders.north44_27_30
private theorem trial0 : blockTotal (blockTerm 44 91147274934564028416 645) 129 = 2437222068803612480338040365434 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 44 91147274934564028416 645) (129+x)) 129 = 37158561532606965405092274540958 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 44 91147274934564028416 645) (258+x)) 129 = 374103784413135878587387063380945 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 44 91147274934564028416 645) (387+x)) 129 = 2185827209304567404075149769749556 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 44 91147274934564028416 645) (516+x)) 129 = 3051952338995402393110298888396077 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 44 1268213655067532032 30 691 (fun _ => (645,91147274934564028416))) (0+x)) 100 = 89170291443004193684701881436080965284021828141715804428545 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 44 1268213655067532032 30 691 (fun _ => (645,91147274934564028416))) (0+x)) (100+x)) 100 = 1221248032484785702030264684814322615018581892216981572363563 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 44 1268213655067532032 30 691 (fun _ => (645,91147274934564028416))) (0+x)) (200+x)) 100 = 13371206886637095415007278992786239840445993702545115533050356 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 44 1268213655067532032 30 691 (fun _ => (645,91147274934564028416))) (0+x)) (300+x)) 100 = 118798971132963843154908501184676196010740262665024632407491026 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 44 1268213655067532032 30 691 (fun _ => (645,91147274934564028416))) (0+x)) (400+x)) 100 = 882806858203004352840324879584877622066030520791456938091288889 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 44 1268213655067532032 30 691 (fun _ => (645,91147274934564028416))) (500+x)) 100 = 5927990097821967356880041633123902397681683859781873021029597847 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 44 1268213655067532032 30 691 (fun _ => (645,91147274934564028416))) (500+x)) (100+x)) 100 = 47940521541619019624762269187343048912747234075687573347886884583 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 44 1268213655067532032 30 691 (fun _ => (645,91147274934564028416))) (500+x)) (200+x)) 100 = 44987617429120133778375375238493322410060234550175315533832382960 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 44 1268213655067532032 30 691 (fun _ => (645,91147274934564028416))) (500+x)) (300+x)) 100 = 8530944479394011106496800406624461974980700910387494903552304010 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 44 1268213655067532032 30 691 (fun _ => (645,91147274934564028416))) (500+x)) (400+x)) 100 = 1243598593929871037172380319182443037099308817473974447140989243 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 44 1268213655067532032 30 691 (fun _ => (645,91147274934564028416))) (1000+x)) 100 = 143289950771099194033315487987129556079375979152354996504944825 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 44 1268213655067532032 30 691 (fun _ => (645,91147274934564028416))) (1000+x)) (100+x)) 100 = 12960792774886752504547276510663715443582948971260625986527112 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 44 1268213655067532032 30 691 (fun _ => (645,91147274934564028416))) (1000+x)) (200+x)) 100 = 916833690127087590283958705223550696872854963017698597810301 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 44 1268213655067532032 30 691 (fun _ => (645,91147274934564028416))) (1000+x)) (300+x)) 100 = 50695960263700685852156643921274373743161349976168065396451 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 44 1268213655067532032 30 691 (fun _ => (645,91147274934564028416))) (1000+x)) (400+x)) 100 = 2190656217320017009556954293746686464196907257763132494411 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 44 1268213655067532032 30 691 (fun _ => (645,91147274934564028416))) (1500+x)) 100 = 73961264952619799917414164571458362624955627567734385709 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 44 1268213655067532032 30 691 (fun _ => (645,91147274934564028416))) (1500+x)) (100+x)) 100 = 1950648274888150832386451068190830056947690430134182601 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 44 1268213655067532032 30 691 (fun _ => (645,91147274934564028416))) (1500+x)) (200+x)) 100 = 40180615000797965703010564532533749330695226377278111 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 44 1268213655067532032 30 691 (fun _ => (645,91147274934564028416))) (1500+x)) (300+x)) 100 = 646307273392711700185158177579472021400913315978435 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 44 1268213655067532032 30 691 (fun _ => (645,91147274934564028416))) (1500+x)) (400+x)) 100 = 8116560287759729837017498559011399318013845593236 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsNorthOrders.north44_27_30
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsNorthPack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries_Edge27 {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def north44_27_36 : Quote := ⟨44,27,36,991512493961888512,239500174131660068,706,338,72,62644544853529616384⟩
theorem north44_27_36_ok : Good north44_27_36 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Edge27 (q:=north44_27_36) (h:=660) (by decide +kernel) Acc.RowsNorthOrders.north44_27_36.trialOK_here Acc.RowsNorthOrders.north44_27_36.pricing⟩

def north43_27_36 : Quote := ⟨43,27,36,991512493961888512,262551838813405854,707,343,72,70985569093854257152⟩
theorem north43_27_36_ok : Good north43_27_36 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Edge27 (q:=north43_27_36) (h:=660) (by decide +kernel) Acc.RowsNorthOrders.north43_27_36.trialOK_here Acc.RowsNorthOrders.north43_27_36.pricing⟩

def north44_27_30 : Quote := ⟨44,27,30,1268213655067532032,253194659914096784,691,353,69,91147274934564028416⟩
theorem north44_27_30_ok : Good north44_27_30 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Edge27 (q:=north44_27_30) (h:=645) (by decide +kernel) Acc.RowsNorthOrders.north44_27_30.trialOK_here Acc.RowsNorthOrders.north44_27_30.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsNorthPack

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsCredit
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Rows60Rapid Rows60Pack Rows40Pack Rows34Pack RowsLowerPack RowsNorthPack
set_option maxHeartbeats 75000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {s i j : ℕ}

private theorem radius_next_step_Edge27 {r s j : ℕ} (h : ¬radius s j ≤ 25*r) :
    25*(r+1) ≤ radius s j := by
  unfold radius at h ⊢
  omega

private def z27a0x60 : Policy := ⟨60,28,13200,33,1213,1089,759,0⟩
private theorem z27a0x60_facts : Facts z27a0x60 := facts (by decide +kernel)
private theorem z27a0x60_r12725 : Region z27a0x60 north43_27_36 27 12725 13200 61 := by decide +kernel
private theorem z27a0x60_r13225 : Region z27a0x60 north43_27_36 27 13225 14500 61 := by decide +kernel
private theorem z27a0x60_r14525 : Region z27a0x60 north43_27_36 27 14525 15525 61 := by decide +kernel

private theorem z27a0x60_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 60 ≤ i-j) (hD : i-j ≤ 61)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx13200 : radius s j ≤ 13200
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x60_facts north43_27_36_ok z27a0x60_r12725 hii hi
      hr hx13200
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 60 north43_27_36.m hd (by decide +kernel))
  by_cases hx14500 : radius s j ≤ 14500
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x60_facts north43_27_36_ok z27a0x60_r13225 hii hi
      (radius_next_step_Edge27 (r:=528) hx13200) hx14500
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 60 north43_27_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x60_facts north43_27_36_ok z27a0x60_r14525 hii hi
      (radius_next_step_Edge27 (r:=580) hx14500) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 60 north43_27_36.m hd (by decide +kernel))

private def z27a0x62 : Policy := ⟨62,28,13600,34,1177,1156,816,479⟩
private theorem z27a0x62_facts : Facts z27a0x62 := facts (by decide +kernel)
private theorem z27a0x62_r12725 : Region z27a0x62 north43_27_36 27 12725 12950 64 := by decide +kernel
private theorem z27a0x62_r12975 : Region z27a0x62 north43_27_36 27 12975 13550 64 := by decide +kernel
private theorem z27a0x62_r13575 : Region z27a0x62 north43_27_36 27 13575 15050 64 := by decide +kernel
private theorem z27a0x62_r15075 : Region z27a0x62 north43_27_36 27 15075 15525 64 := by decide +kernel

private theorem z27a0x62_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 62 ≤ i-j) (hD : i-j ≤ 64)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx12950 : radius s j ≤ 12950
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x62_facts north43_27_36_ok z27a0x62_r12725 hii hi
      hr hx12950
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 62 north43_27_36.m hd (by decide +kernel))
  by_cases hx13550 : radius s j ≤ 13550
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x62_facts north43_27_36_ok z27a0x62_r12975 hii hi
      (radius_next_step_Edge27 (r:=518) hx12950) hx13550
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 62 north43_27_36.m hd (by decide +kernel))
  by_cases hx15050 : radius s j ≤ 15050
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x62_facts north43_27_36_ok z27a0x62_r13575 hii hi
      (radius_next_step_Edge27 (r:=542) hx13550) hx15050
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 62 north43_27_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x62_facts north43_27_36_ok z27a0x62_r15075 hii hi
      (radius_next_step_Edge27 (r:=602) hx15050) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 62 north43_27_36.m hd (by decide +kernel))

private def z27a0x65 : Policy := ⟨65,28,13600,38,1177,1292,912,429⟩
private theorem z27a0x65_facts : Facts z27a0x65 := facts (by decide +kernel)
private theorem z27a0x65_r12725 : Region z27a0x65 north43_27_36 27 12725 12950 67 := by decide +kernel
private theorem z27a0x65_r12975 : Region z27a0x65 north43_27_36 27 12975 13550 67 := by decide +kernel
private theorem z27a0x65_r13575 : Region z27a0x65 north43_27_36 27 13575 15000 67 := by decide +kernel
private theorem z27a0x65_r15025 : Region z27a0x65 north43_27_36 27 15025 15525 67 := by decide +kernel

private theorem z27a0x65_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 65 ≤ i-j) (hD : i-j ≤ 67)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx12950 : radius s j ≤ 12950
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x65_facts north43_27_36_ok z27a0x65_r12725 hii hi
      hr hx12950
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 65 north43_27_36.m hd (by decide +kernel))
  by_cases hx13550 : radius s j ≤ 13550
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x65_facts north43_27_36_ok z27a0x65_r12975 hii hi
      (radius_next_step_Edge27 (r:=518) hx12950) hx13550
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 65 north43_27_36.m hd (by decide +kernel))
  by_cases hx15000 : radius s j ≤ 15000
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x65_facts north43_27_36_ok z27a0x65_r13575 hii hi
      (radius_next_step_Edge27 (r:=542) hx13550) hx15000
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 65 north43_27_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x65_facts north43_27_36_ok z27a0x65_r15025 hii hi
      (radius_next_step_Edge27 (r:=600) hx15000) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 65 north43_27_36.m hd (by decide +kernel))

private def z27a0x68 : Policy := ⟨68,28,13600,42,1177,1428,1008,397⟩
private theorem z27a0x68_facts : Facts z27a0x68 := facts (by decide +kernel)
private theorem z27a0x68_r12725 : Region z27a0x68 north43_27_36 27 12725 12900 70 := by decide +kernel
private theorem z27a0x68_r12925 : Region z27a0x68 north43_27_36 27 12925 13350 70 := by decide +kernel
private theorem z27a0x68_r13375 : Region z27a0x68 north43_27_36 27 13375 14375 70 := by decide +kernel
private theorem z27a0x68_r14400 : Region z27a0x68 north43_27_36 27 14400 15525 70 := by decide +kernel

private theorem z27a0x68_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 68 ≤ i-j) (hD : i-j ≤ 70)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx12900 : radius s j ≤ 12900
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x68_facts north43_27_36_ok z27a0x68_r12725 hii hi
      hr hx12900
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 68 north43_27_36.m hd (by decide +kernel))
  by_cases hx13350 : radius s j ≤ 13350
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x68_facts north43_27_36_ok z27a0x68_r12925 hii hi
      (radius_next_step_Edge27 (r:=516) hx12900) hx13350
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 68 north43_27_36.m hd (by decide +kernel))
  by_cases hx14375 : radius s j ≤ 14375
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x68_facts north43_27_36_ok z27a0x68_r13375 hii hi
      (radius_next_step_Edge27 (r:=534) hx13350) hx14375
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 68 north43_27_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x68_facts north43_27_36_ok z27a0x68_r14400 hii hi
      (radius_next_step_Edge27 (r:=575) hx14375) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 68 north43_27_36.m hd (by decide +kernel))

private def z27a0x71 : Policy := ⟨71,28,14400,42,1112,1512,1092,8324⟩
private theorem z27a0x71_facts : Facts z27a0x71 := facts (by decide +kernel)
private theorem z27a0x71_r12725 : Region z27a0x71 north43_27_36 27 12725 12800 73 := by decide +kernel
private theorem z27a0x71_r12825 : Region z27a0x71 north43_27_36 27 12825 13025 73 := by decide +kernel
private theorem z27a0x71_r13050 : Region z27a0x71 north43_27_36 27 13050 13500 73 := by decide +kernel
private theorem z27a0x71_r13525 : Region z27a0x71 north43_27_36 27 13525 14550 73 := by decide +kernel
private theorem z27a0x71_r14575 : Region z27a0x71 north43_27_36 27 14575 15525 73 := by decide +kernel

private theorem z27a0x71_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 71 ≤ i-j) (hD : i-j ≤ 73)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx12800 : radius s j ≤ 12800
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x71_facts north43_27_36_ok z27a0x71_r12725 hii hi
      hr hx12800
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 71 north43_27_36.m hd (by decide +kernel))
  by_cases hx13025 : radius s j ≤ 13025
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x71_facts north43_27_36_ok z27a0x71_r12825 hii hi
      (radius_next_step_Edge27 (r:=512) hx12800) hx13025
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 71 north43_27_36.m hd (by decide +kernel))
  by_cases hx13500 : radius s j ≤ 13500
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x71_facts north43_27_36_ok z27a0x71_r13050 hii hi
      (radius_next_step_Edge27 (r:=521) hx13025) hx13500
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 71 north43_27_36.m hd (by decide +kernel))
  by_cases hx14550 : radius s j ≤ 14550
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x71_facts north43_27_36_ok z27a0x71_r13525 hii hi
      (radius_next_step_Edge27 (r:=540) hx13500) hx14550
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 71 north43_27_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x71_facts north43_27_36_ok z27a0x71_r14575 hii hi
      (radius_next_step_Edge27 (r:=582) hx14550) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 71 north43_27_36.m hd (by decide +kernel))

private def z27a0x74 : Policy := ⟨74,28,15200,42,1053,1596,1176,36163⟩
private theorem z27a0x74_facts : Facts z27a0x74 := facts (by decide +kernel)
private theorem z27a0x74_r12725 : Region z27a0x74 north43_27_36 27 12725 12925 75 := by decide +kernel
private theorem z27a0x74_r12950 : Region z27a0x74 north43_27_36 27 12950 13400 75 := by decide +kernel
private theorem z27a0x74_r13425 : Region z27a0x74 north43_27_36 27 13425 14425 75 := by decide +kernel
private theorem z27a0x74_r14450 : Region z27a0x74 north43_27_36 27 14450 15525 75 := by decide +kernel

private theorem z27a0x74_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 74 ≤ i-j) (hD : i-j ≤ 75)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx12925 : radius s j ≤ 12925
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x74_facts north43_27_36_ok z27a0x74_r12725 hii hi
      hr hx12925
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 74 north43_27_36.m hd (by decide +kernel))
  by_cases hx13400 : radius s j ≤ 13400
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x74_facts north43_27_36_ok z27a0x74_r12950 hii hi
      (radius_next_step_Edge27 (r:=517) hx12925) hx13400
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 74 north43_27_36.m hd (by decide +kernel))
  by_cases hx14425 : radius s j ≤ 14425
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x74_facts north43_27_36_ok z27a0x74_r13425 hii hi
      (radius_next_step_Edge27 (r:=536) hx13400) hx14425
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 74 north43_27_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x74_facts north43_27_36_ok z27a0x74_r14450 hii hi
      (radius_next_step_Edge27 (r:=577) hx14425) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 74 north43_27_36.m hd (by decide +kernel))

private def z27a0x76 : Policy := ⟨76,28,14800,46,1082,1702,1242,17074⟩
private theorem z27a0x76_facts : Facts z27a0x76 := facts (by decide +kernel)
private theorem z27a0x76_r12725 : Region z27a0x76 north43_27_36 27 12725 12775 77 := by decide +kernel
private theorem z27a0x76_r12800 : Region z27a0x76 north43_27_36 27 12800 12950 77 := by decide +kernel
private theorem z27a0x76_r12975 : Region z27a0x76 north43_27_36 27 12975 13275 77 := by decide +kernel
private theorem z27a0x76_r13300 : Region z27a0x76 north43_27_36 27 13300 13950 77 := by decide +kernel
private theorem z27a0x76_r13975 : Region z27a0x76 north43_27_36 27 13975 15325 77 := by decide +kernel
private theorem z27a0x76_r15350 : Region z27a0x76 north43_27_36 27 15350 15525 77 := by decide +kernel

private theorem z27a0x76_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 76 ≤ i-j) (hD : i-j ≤ 77)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx12775 : radius s j ≤ 12775
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x76_facts north43_27_36_ok z27a0x76_r12725 hii hi
      hr hx12775
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 76 north43_27_36.m hd (by decide +kernel))
  by_cases hx12950 : radius s j ≤ 12950
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x76_facts north43_27_36_ok z27a0x76_r12800 hii hi
      (radius_next_step_Edge27 (r:=511) hx12775) hx12950
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 76 north43_27_36.m hd (by decide +kernel))
  by_cases hx13275 : radius s j ≤ 13275
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x76_facts north43_27_36_ok z27a0x76_r12975 hii hi
      (radius_next_step_Edge27 (r:=518) hx12950) hx13275
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 76 north43_27_36.m hd (by decide +kernel))
  by_cases hx13950 : radius s j ≤ 13950
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x76_facts north43_27_36_ok z27a0x76_r13300 hii hi
      (radius_next_step_Edge27 (r:=531) hx13275) hx13950
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 76 north43_27_36.m hd (by decide +kernel))
  by_cases hx15325 : radius s j ≤ 15325
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x76_facts north43_27_36_ok z27a0x76_r13975 hii hi
      (radius_next_step_Edge27 (r:=558) hx13950) hx15325
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 76 north43_27_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x76_facts north43_27_36_ok z27a0x76_r15350 hii hi
      (radius_next_step_Edge27 (r:=613) hx15325) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 76 north43_27_36.m hd (by decide +kernel))

private def z27a0x78 : Policy := ⟨78,28,14000,53,1143,1855,1325,2064⟩
private theorem z27a0x78_facts : Facts z27a0x78 := facts (by decide +kernel)
private theorem z27a0x78_r12725 : Region z27a0x78 north43_27_36 27 12725 12875 78 := by decide +kernel
private theorem z27a0x78_r12900 : Region z27a0x78 north43_27_36 27 12900 13225 78 := by decide +kernel
private theorem z27a0x78_r13250 : Region z27a0x78 north43_27_36 27 13250 13950 78 := by decide +kernel
private theorem z27a0x78_r13975 : Region z27a0x78 north43_27_36 27 13975 15400 78 := by decide +kernel
private theorem z27a0x78_r15425 : Region z27a0x78 north43_27_36 27 15425 15525 78 := by decide +kernel

private theorem z27a0x78_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 78 ≤ i-j) (hD : i-j ≤ 78)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx12875 : radius s j ≤ 12875
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x78_facts north43_27_36_ok z27a0x78_r12725 hii hi
      hr hx12875
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 78 north43_27_36.m hd (by decide +kernel))
  by_cases hx13225 : radius s j ≤ 13225
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x78_facts north43_27_36_ok z27a0x78_r12900 hii hi
      (radius_next_step_Edge27 (r:=515) hx12875) hx13225
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 78 north43_27_36.m hd (by decide +kernel))
  by_cases hx13950 : radius s j ≤ 13950
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x78_facts north43_27_36_ok z27a0x78_r13250 hii hi
      (radius_next_step_Edge27 (r:=529) hx13225) hx13950
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 78 north43_27_36.m hd (by decide +kernel))
  by_cases hx15400 : radius s j ≤ 15400
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x78_facts north43_27_36_ok z27a0x78_r13975 hii hi
      (radius_next_step_Edge27 (r:=558) hx13950) hx15400
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 78 north43_27_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x78_facts north43_27_36_ok z27a0x78_r15425 hii hi
      (radius_next_step_Edge27 (r:=616) hx15400) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 78 north43_27_36.m hd (by decide +kernel))

private def z27a0x79 : Policy := ⟨79,28,14400,52,1112,1872,1352,6597⟩
private theorem z27a0x79_facts : Facts z27a0x79 := facts (by decide +kernel)
private theorem z27a0x79_r12725 : Region z27a0x79 north43_27_36 27 12725 12825 79 := by decide +kernel
private theorem z27a0x79_r12850 : Region z27a0x79 north43_27_36 27 12850 13100 79 := by decide +kernel
private theorem z27a0x79_r13125 : Region z27a0x79 north43_27_36 27 13125 13625 79 := by decide +kernel
private theorem z27a0x79_r13650 : Region z27a0x79 north43_27_36 27 13650 14625 79 := by decide +kernel
private theorem z27a0x79_r14650 : Region z27a0x79 north43_27_36 27 14650 15525 79 := by decide +kernel

private theorem z27a0x79_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 79 ≤ i-j) (hD : i-j ≤ 79)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx12825 : radius s j ≤ 12825
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x79_facts north43_27_36_ok z27a0x79_r12725 hii hi
      hr hx12825
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 79 north43_27_36.m hd (by decide +kernel))
  by_cases hx13100 : radius s j ≤ 13100
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x79_facts north43_27_36_ok z27a0x79_r12850 hii hi
      (radius_next_step_Edge27 (r:=513) hx12825) hx13100
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 79 north43_27_36.m hd (by decide +kernel))
  by_cases hx13625 : radius s j ≤ 13625
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x79_facts north43_27_36_ok z27a0x79_r13125 hii hi
      (radius_next_step_Edge27 (r:=524) hx13100) hx13625
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 79 north43_27_36.m hd (by decide +kernel))
  by_cases hx14625 : radius s j ≤ 14625
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x79_facts north43_27_36_ok z27a0x79_r13650 hii hi
      (radius_next_step_Edge27 (r:=545) hx13625) hx14625
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 79 north43_27_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x79_facts north43_27_36_ok z27a0x79_r14650 hii hi
      (radius_next_step_Edge27 (r:=585) hx14625) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 79 north43_27_36.m hd (by decide +kernel))

private def z27a0x80 : Policy := ⟨80,28,15200,49,1053,1862,1372,30089⟩
private theorem z27a0x80_facts : Facts z27a0x80 := facts (by decide +kernel)
private theorem z27a0x80_r12725 : Region z27a0x80 north44_27_36 27 12725 13025 82 := by decide +kernel
private theorem z27a0x80_r13050 : Region z27a0x80 north44_27_36 27 13050 13650 82 := by decide +kernel
private theorem z27a0x80_r13675 : Region z27a0x80 north44_27_36 27 13675 14900 82 := by decide +kernel
private theorem z27a0x80_r14925 : Region z27a0x80 north44_27_36 27 14925 15525 82 := by decide +kernel

private theorem z27a0x80_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 80 ≤ i-j) (hD : i-j ≤ 82)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx13025 : radius s j ≤ 13025
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x80_facts north44_27_36_ok z27a0x80_r12725 hii hi
      hr hx13025
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 80 north44_27_36.m hd (by decide +kernel))
  by_cases hx13650 : radius s j ≤ 13650
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x80_facts north44_27_36_ok z27a0x80_r13050 hii hi
      (radius_next_step_Edge27 (r:=521) hx13025) hx13650
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 80 north44_27_36.m hd (by decide +kernel))
  by_cases hx14900 : radius s j ≤ 14900
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x80_facts north44_27_36_ok z27a0x80_r13675 hii hi
      (radius_next_step_Edge27 (r:=546) hx13650) hx14900
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 80 north44_27_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x80_facts north44_27_36_ok z27a0x80_r14925 hii hi
      (radius_next_step_Edge27 (r:=596) hx14900) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 80 north44_27_36.m hd (by decide +kernel))

private def z27a0x83 : Policy := ⟨83,28,15600,50,1026,1950,1450,48752⟩
private theorem z27a0x83_facts : Facts z27a0x83 := facts (by decide +kernel)
private theorem z27a0x83_r12725 : Region z27a0x83 north44_27_36 27 12725 12925 84 := by decide +kernel
private theorem z27a0x83_r12950 : Region z27a0x83 north44_27_36 27 12950 13375 84 := by decide +kernel
private theorem z27a0x83_r13400 : Region z27a0x83 north44_27_36 27 13400 14225 84 := by decide +kernel
private theorem z27a0x83_r14250 : Region z27a0x83 north44_27_36 27 14250 15525 84 := by decide +kernel

private theorem z27a0x83_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 83 ≤ i-j) (hD : i-j ≤ 84)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx12925 : radius s j ≤ 12925
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x83_facts north44_27_36_ok z27a0x83_r12725 hii hi
      hr hx12925
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 83 north44_27_36.m hd (by decide +kernel))
  by_cases hx13375 : radius s j ≤ 13375
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x83_facts north44_27_36_ok z27a0x83_r12950 hii hi
      (radius_next_step_Edge27 (r:=517) hx12925) hx13375
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 83 north44_27_36.m hd (by decide +kernel))
  by_cases hx14225 : radius s j ≤ 14225
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x83_facts north44_27_36_ok z27a0x83_r13400 hii hi
      (radius_next_step_Edge27 (r:=535) hx13375) hx14225
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 83 north44_27_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x83_facts north44_27_36_ok z27a0x83_r14250 hii hi
      (radius_next_step_Edge27 (r:=569) hx14225) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 83 north44_27_36.m hd (by decide +kernel))

private def z27a0x85 : Policy := ⟨85,28,15200,55,1053,2090,1540,26216⟩
private theorem z27a0x85_facts : Facts z27a0x85 := facts (by decide +kernel)
private theorem z27a0x85_r12725 : Region z27a0x85 north44_27_36 27 12725 12775 86 := by decide +kernel
private theorem z27a0x85_r12800 : Region z27a0x85 north44_27_36 27 12800 12950 86 := by decide +kernel
private theorem z27a0x85_r12975 : Region z27a0x85 north44_27_36 27 12975 13250 86 := by decide +kernel
private theorem z27a0x85_r13275 : Region z27a0x85 north44_27_36 27 13275 13800 86 := by decide +kernel
private theorem z27a0x85_r13825 : Region z27a0x85 north44_27_36 27 13825 14775 86 := by decide +kernel
private theorem z27a0x85_r14800 : Region z27a0x85 north44_27_36 27 14800 15525 86 := by decide +kernel

private theorem z27a0x85_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 85 ≤ i-j) (hD : i-j ≤ 86)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx12775 : radius s j ≤ 12775
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x85_facts north44_27_36_ok z27a0x85_r12725 hii hi
      hr hx12775
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 85 north44_27_36.m hd (by decide +kernel))
  by_cases hx12950 : radius s j ≤ 12950
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x85_facts north44_27_36_ok z27a0x85_r12800 hii hi
      (radius_next_step_Edge27 (r:=511) hx12775) hx12950
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 85 north44_27_36.m hd (by decide +kernel))
  by_cases hx13250 : radius s j ≤ 13250
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x85_facts north44_27_36_ok z27a0x85_r12975 hii hi
      (radius_next_step_Edge27 (r:=518) hx12950) hx13250
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 85 north44_27_36.m hd (by decide +kernel))
  by_cases hx13800 : radius s j ≤ 13800
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x85_facts north44_27_36_ok z27a0x85_r13275 hii hi
      (radius_next_step_Edge27 (r:=530) hx13250) hx13800
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 85 north44_27_36.m hd (by decide +kernel))
  by_cases hx14775 : radius s j ≤ 14775
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x85_facts north44_27_36_ok z27a0x85_r13825 hii hi
      (radius_next_step_Edge27 (r:=552) hx13800) hx14775
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 85 north44_27_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x85_facts north44_27_36_ok z27a0x85_r14800 hii hi
      (radius_next_step_Edge27 (r:=591) hx14775) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 85 north44_27_36.m hd (by decide +kernel))

private def z27a0x87 : Policy := ⟨87,28,16000,53,1000,2120,1590,70849⟩
private theorem z27a0x87_facts : Facts z27a0x87 := facts (by decide +kernel)
private theorem z27a0x87_r12725 : Region z27a0x87 north44_27_36 27 12725 12850 87 := by decide +kernel
private theorem z27a0x87_r12875 : Region z27a0x87 north44_27_36 27 12875 13125 87 := by decide +kernel
private theorem z27a0x87_r13150 : Region z27a0x87 north44_27_36 27 13150 13600 87 := by decide +kernel
private theorem z27a0x87_r13625 : Region z27a0x87 north44_27_36 27 13625 14450 87 := by decide +kernel
private theorem z27a0x87_r14475 : Region z27a0x87 north44_27_36 27 14475 15525 87 := by decide +kernel

private theorem z27a0x87_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 87 ≤ i-j) (hD : i-j ≤ 87)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12725 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx12850 : radius s j ≤ 12850
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x87_facts north44_27_36_ok z27a0x87_r12725 hii hi
      hr hx12850
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 87 north44_27_36.m hd (by decide +kernel))
  by_cases hx13125 : radius s j ≤ 13125
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x87_facts north44_27_36_ok z27a0x87_r12875 hii hi
      (radius_next_step_Edge27 (r:=514) hx12850) hx13125
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 87 north44_27_36.m hd (by decide +kernel))
  by_cases hx13600 : radius s j ≤ 13600
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x87_facts north44_27_36_ok z27a0x87_r13150 hii hi
      (radius_next_step_Edge27 (r:=525) hx13125) hx13600
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 87 north44_27_36.m hd (by decide +kernel))
  by_cases hx14450 : radius s j ≤ 14450
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x87_facts north44_27_36_ok z27a0x87_r13625 hii hi
      (radius_next_step_Edge27 (r:=544) hx13600) hx14450
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 87 north44_27_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x87_facts north44_27_36_ok z27a0x87_r14475 hii hi
      (radius_next_step_Edge27 (r:=578) hx14450) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 87 north44_27_36.m hd (by decide +kernel))

private def z27a0x88 : Policy := ⟨88,28,16000,54,1000,2160,1620,68955⟩
private theorem z27a0x88_facts : Facts z27a0x88 := facts (by decide +kernel)
private theorem z27a0x88_r12750 : Region z27a0x88 north44_27_36 27 12750 12750 88 := by decide +kernel
private theorem z27a0x88_r12775 : Region z27a0x88 north44_27_36 27 12775 12800 88 := by decide +kernel
private theorem z27a0x88_r12825 : Region z27a0x88 north44_27_36 27 12825 12900 88 := by decide +kernel
private theorem z27a0x88_r12925 : Region z27a0x88 north44_27_36 27 12925 13075 88 := by decide +kernel
private theorem z27a0x88_r13100 : Region z27a0x88 north44_27_36 27 13100 13350 88 := by decide +kernel
private theorem z27a0x88_r13375 : Region z27a0x88 north44_27_36 27 13375 13825 88 := by decide +kernel
private theorem z27a0x88_r13850 : Region z27a0x88 north44_27_36 27 13850 14650 88 := by decide +kernel
private theorem z27a0x88_r14675 : Region z27a0x88 north44_27_36 27 14675 15525 88 := by decide +kernel

private theorem z27a0x88_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 88 ≤ i-j) (hD : i-j ≤ 88)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hj' : 110 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12750 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx12750 : radius s j ≤ 12750
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x88_facts north44_27_36_ok z27a0x88_r12750 hii hi
      hr hx12750
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 88 north44_27_36.m hd (by decide +kernel))
  by_cases hx12800 : radius s j ≤ 12800
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x88_facts north44_27_36_ok z27a0x88_r12775 hii hi
      (radius_next_step_Edge27 (r:=510) hx12750) hx12800
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 88 north44_27_36.m hd (by decide +kernel))
  by_cases hx12900 : radius s j ≤ 12900
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x88_facts north44_27_36_ok z27a0x88_r12825 hii hi
      (radius_next_step_Edge27 (r:=512) hx12800) hx12900
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 88 north44_27_36.m hd (by decide +kernel))
  by_cases hx13075 : radius s j ≤ 13075
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x88_facts north44_27_36_ok z27a0x88_r12925 hii hi
      (radius_next_step_Edge27 (r:=516) hx12900) hx13075
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 88 north44_27_36.m hd (by decide +kernel))
  by_cases hx13350 : radius s j ≤ 13350
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x88_facts north44_27_36_ok z27a0x88_r13100 hii hi
      (radius_next_step_Edge27 (r:=523) hx13075) hx13350
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 88 north44_27_36.m hd (by decide +kernel))
  by_cases hx13825 : radius s j ≤ 13825
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x88_facts north44_27_36_ok z27a0x88_r13375 hii hi
      (radius_next_step_Edge27 (r:=534) hx13350) hx13825
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 88 north44_27_36.m hd (by decide +kernel))
  by_cases hx14650 : radius s j ≤ 14650
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x88_facts north44_27_36_ok z27a0x88_r13850 hii hi
      (radius_next_step_Edge27 (r:=553) hx13825) hx14650
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 88 north44_27_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x88_facts north44_27_36_ok z27a0x88_r14675 hii hi
      (radius_next_step_Edge27 (r:=586) hx14650) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 88 north44_27_36.m hd (by decide +kernel))

private def z27a0x89 : Policy := ⟨89,28,16000,55,1000,2200,1650,67062⟩
private theorem z27a0x89_facts : Facts z27a0x89 := facts (by decide +kernel)
private theorem z27a0x89_r12775 : Region z27a0x89 trial45_27_27 27 12775 13000 89 := by decide +kernel
private theorem z27a0x89_r13025 : Region z27a0x89 trial45_27_27 27 13025 13600 89 := by decide +kernel
private theorem z27a0x89_r13625 : Region z27a0x89 trial45_27_27 27 13625 15000 89 := by decide +kernel
private theorem z27a0x89_r15025 : Region z27a0x89 trial45_27_27 27 15025 15525 89 := by decide +kernel

private theorem z27a0x89_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 89 ≤ i-j) (hD : i-j ≤ 89)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hj' : 111 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 111 by omega) (show j+1 ≤ 111 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12775 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx13000 : radius s j ≤ 13000
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x89_facts trial45_27_27_ok z27a0x89_r12775 hii hi
      hr hx13000
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 89 trial45_27_27.m hd (by decide +kernel))
  by_cases hx13600 : radius s j ≤ 13600
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x89_facts trial45_27_27_ok z27a0x89_r13025 hii hi
      (radius_next_step_Edge27 (r:=520) hx13000) hx13600
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 89 trial45_27_27.m hd (by decide +kernel))
  by_cases hx15000 : radius s j ≤ 15000
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x89_facts trial45_27_27_ok z27a0x89_r13625 hii hi
      (radius_next_step_Edge27 (r:=544) hx13600) hx15000
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 89 trial45_27_27.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x89_facts trial45_27_27_ok z27a0x89_r15025 hii hi
      (radius_next_step_Edge27 (r:=600) hx15000) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 89 trial45_27_27.m hd (by decide +kernel))

private def z27a0x90 : Policy := ⟨90,28,16400,54,976,2214,1674,99900⟩
private theorem z27a0x90_facts : Facts z27a0x90 := facts (by decide +kernel)
private theorem z27a0x90_r12775 : Region z27a0x90 trial45_27_27 27 12775 12900 90 := by decide +kernel
private theorem z27a0x90_r12925 : Region z27a0x90 trial45_27_27 27 12925 13250 90 := by decide +kernel
private theorem z27a0x90_r13275 : Region z27a0x90 trial45_27_27 27 13275 14050 90 := by decide +kernel
private theorem z27a0x90_r14075 : Region z27a0x90 trial45_27_27 27 14075 15525 90 := by decide +kernel

private theorem z27a0x90_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 90 ≤ i-j) (hD : i-j ≤ 90)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hj' : 111 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 111 by omega) (show j+1 ≤ 111 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12775 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx12900 : radius s j ≤ 12900
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x90_facts trial45_27_27_ok z27a0x90_r12775 hii hi
      hr hx12900
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 90 trial45_27_27.m hd (by decide +kernel))
  by_cases hx13250 : radius s j ≤ 13250
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x90_facts trial45_27_27_ok z27a0x90_r12925 hii hi
      (radius_next_step_Edge27 (r:=516) hx12900) hx13250
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 90 trial45_27_27.m hd (by decide +kernel))
  by_cases hx14050 : radius s j ≤ 14050
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x90_facts trial45_27_27_ok z27a0x90_r13275 hii hi
      (radius_next_step_Edge27 (r:=530) hx13250) hx14050
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 90 trial45_27_27.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x90_facts trial45_27_27_ok z27a0x90_r14075 hii hi
      (radius_next_step_Edge27 (r:=562) hx14050) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 90 trial45_27_27.m hd (by decide +kernel))

private def z27a0x91 : Policy := ⟨91,28,16800,53,953,2226,1696,142329⟩
private theorem z27a0x91_facts : Facts z27a0x91 := facts (by decide +kernel)
private theorem z27a0x91_r12800 : Region z27a0x91 trial46_27_27 27 12800 13250 93 := by decide +kernel
private theorem z27a0x91_r13275 : Region z27a0x91 trial46_27_27 27 13275 14350 93 := by decide +kernel
private theorem z27a0x91_r14375 : Region z27a0x91 trial46_27_27 27 14375 15525 93 := by decide +kernel

private theorem z27a0x91_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 91 ≤ i-j) (hD : i-j ≤ 93)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hj' : 112 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 112 by omega) (show j+1 ≤ 112 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12800 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx13250 : radius s j ≤ 13250
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x91_facts trial46_27_27_ok z27a0x91_r12800 hii hi
      hr hx13250
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 91 trial46_27_27.m hd (by decide +kernel))
  by_cases hx14350 : radius s j ≤ 14350
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x91_facts trial46_27_27_ok z27a0x91_r13275 hii hi
      (radius_next_step_Edge27 (r:=530) hx13250) hx14350
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 91 trial46_27_27.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x91_facts trial46_27_27_ok z27a0x91_r14375 hii hi
      (radius_next_step_Edge27 (r:=574) hx14350) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 91 trial46_27_27.m hd (by decide +kernel))

private def z27a0x94 : Policy := ⟨94,28,16400,57,976,2337,1767,89904⟩
private theorem z27a0x94_facts : Facts z27a0x94 := facts (by decide +kernel)
private theorem z27a0x94_r12875 : Region z27a0x94 trial46_27_27 27 12875 13250 95 := by decide +kernel
private theorem z27a0x94_r13275 : Region z27a0x94 trial46_27_27 27 13275 14150 95 := by decide +kernel
private theorem z27a0x94_r14175 : Region z27a0x94 trial46_27_27 27 14175 15525 95 := by decide +kernel

private theorem z27a0x94_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 94 ≤ i-j) (hD : i-j ≤ 95)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hj' : 115 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 115 by omega) (show j+1 ≤ 115 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12875 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx13250 : radius s j ≤ 13250
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x94_facts trial46_27_27_ok z27a0x94_r12875 hii hi
      hr hx13250
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 94 trial46_27_27.m hd (by decide +kernel))
  by_cases hx14150 : radius s j ≤ 14150
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x94_facts trial46_27_27_ok z27a0x94_r13275 hii hi
      (radius_next_step_Edge27 (r:=530) hx13250) hx14150
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 94 trial46_27_27.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x94_facts trial46_27_27_ok z27a0x94_r14175 hii hi
      (radius_next_step_Edge27 (r:=566) hx14150) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 94 trial46_27_27.m hd (by decide +kernel))

private def z27a0x96 : Policy := ⟨96,28,16800,57,953,2394,1824,124470⟩
private theorem z27a0x96_facts : Facts z27a0x96 := facts (by decide +kernel)
private theorem z27a0x96_r12900 : Region z27a0x96 brief48_27_24 27 12900 13625 100 := by decide +kernel
private theorem z27a0x96_r13650 : Region z27a0x96 brief48_27_24 27 13650 15525 100 := by decide +kernel

private theorem z27a0x96_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 96 ≤ i-j) (hD : i-j ≤ 100)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hj' : 116 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 116 by omega) (show j+1 ≤ 116 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 12900 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx13625 : radius s j ≤ 13625
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x96_facts brief48_27_24_ok z27a0x96_r12900 hii hi
      hr hx13625
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 96 brief48_27_24.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x96_facts brief48_27_24_ok z27a0x96_r13650 hii hi
      (radius_next_step_Edge27 (r:=545) hx13625) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 96 brief48_27_24.m hd (by decide +kernel))

private def z27a0x101 : Policy := ⟨101,28,17200,59,931,2537,1947,154306⟩
private theorem z27a0x101_facts : Facts z27a0x101 := facts (by decide +kernel)
private theorem z27a0x101_r13000 : Region z27a0x101 brief50_28_28 27 13000 14375 106 := by decide +kernel
private theorem z27a0x101_r14400 : Region z27a0x101 brief50_28_28 27 14400 15525 106 := by decide +kernel

private theorem z27a0x101_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 101 ≤ i-j) (hD : i-j ≤ 106)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hj' : 120 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 120 by omega) (show j+1 ≤ 120 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13000 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx14375 : radius s j ≤ 14375
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x101_facts brief50_28_28_ok z27a0x101_r13000 hii hi
      hr hx14375
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 101 brief50_28_28.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x101_facts brief50_28_28_ok z27a0x101_r14400 hii hi
      (radius_next_step_Edge27 (r:=575) hx14375) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 101 brief50_28_28.m hd (by decide +kernel))

private def z27a0x107 : Policy := ⟨107,28,18000,60,889,2700,2100,242057⟩
private theorem z27a0x107_facts : Facts z27a0x107 := facts (by decide +kernel)
private theorem z27a0x107_r13125 : Region z27a0x107 lower52_27 27 13125 13900 116 := by decide +kernel
private theorem z27a0x107_r13925 : Region z27a0x107 lower52_27 27 13925 15525 116 := by decide +kernel

private theorem z27a0x107_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 107 ≤ i-j) (hD : i-j ≤ 116)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hj' : 125 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 125 by omega) (show j+1 ≤ 125 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13125 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx13900 : radius s j ≤ 13900
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x107_facts lower52_27_ok z27a0x107_r13125 hii hi
      hr hx13900
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 107 lower52_27.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x107_facts lower52_27_ok z27a0x107_r13925 hii hi
      (radius_next_step_Edge27 (r:=556) hx13900) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 107 lower52_27.m hd (by decide +kernel))

private def z27a0x117 : Policy := ⟨117,28,18000,67,889,3015,2345,193912⟩
private theorem z27a0x117_facts : Facts z27a0x117 := facts (by decide +kernel)
private theorem z27a0x117_r13350 : Region z27a0x117 high579 27 13350 15525 124 := by decide +kernel

private theorem z27a0x117_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 117 ≤ i-j) (hD : i-j ≤ 124)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hj' : 134 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 134 by omega) (show j+1 ≤ 134 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13350 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x117_facts high579_ok z27a0x117_r13350 hii hi
      hr hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 117 high579.m hd (by decide +kernel))

private def z27a0x125 : Policy := ⟨125,28,19200,67,834,3216,2546,340256⟩
private theorem z27a0x125_facts : Facts z27a0x125 := facts (by decide +kernel)
private theorem z27a0x125_r13525 : Region z27a0x125 lower60_30 27 13525 13775 142 := by decide +kernel
private theorem z27a0x125_r13800 : Region z27a0x125 lower60_30 27 13800 14375 142 := by decide +kernel
private theorem z27a0x125_r14400 : Region z27a0x125 lower60_30 27 14400 15525 142 := by decide +kernel

private theorem z27a0x125_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 125 ≤ i-j) (hD : i-j ≤ 142)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hj' : 141 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 141 by omega) (show j+1 ≤ 141 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13525 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  by_cases hx13775 : radius s j ≤ 13775
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x125_facts lower60_30_ok z27a0x125_r13525 hii hi
      hr hx13775
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 125 lower60_30.m hd (by decide +kernel))
  by_cases hx14375 : radius s j ≤ 14375
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x125_facts lower60_30_ok z27a0x125_r13800 hii hi
      (radius_next_step_Edge27 (r:=551) hx13775) hx14375
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 125 lower60_30.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x125_facts lower60_30_ok z27a0x125_r14400 hii hi
      (radius_next_step_Edge27 (r:=575) hx14375) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 125 lower60_30.m hd (by decide +kernel))

private def z27a0x143 : Policy := ⟨143,28,20000,75,800,3750,3000,367152⟩
private theorem z27a0x143_facts : Facts z27a0x143 := facts (by decide +kernel)
private theorem z27a0x143_r13925 : Region z27a0x143 high992 27 13925 15525 165 := by decide +kernel

private theorem z27a0x143_reject (hp : p.σ=5) (_hs : 0 ≤ s) (hS : s < 5)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 143 ≤ i-j) (hD : i-j ≤ 165)
    (_hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  have hj' : 157 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 157 by omega) (show j+1 ≤ 157 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13925 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 15525 := by unfold radius;omega
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a0x143_facts high992_ok z27a0x143_r13925 hii hi
      hr hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 143 high992.m hd (by decide +kernel))

theorem zone27x0 (hp : p.σ=5) (hs : 0 ≤ s) (hS : s < 5)
    (hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 60 ≤ i-j) (hD : i-j ≤ 165)
    (hm : 400*27+(i-j)*(i-j)<6400+(j+1)*(j+1))
    (hn : Fund p s i j 27 6400) : False := by
  by_cases h61 : i-j ≤ 61
  · exact z27a0x60_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h64 : i-j ≤ 64
  · exact z27a0x62_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h67 : i-j ≤ 67
  · exact z27a0x65_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h70 : i-j ≤ 70
  · exact z27a0x68_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h73 : i-j ≤ 73
  · exact z27a0x71_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h75 : i-j ≤ 75
  · exact z27a0x74_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h77 : i-j ≤ 77
  · exact z27a0x76_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h78 : i-j ≤ 78
  · exact z27a0x78_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h79 : i-j ≤ 79
  · exact z27a0x79_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h82 : i-j ≤ 82
  · exact z27a0x80_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h84 : i-j ≤ 84
  · exact z27a0x83_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h86 : i-j ≤ 86
  · exact z27a0x85_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h87 : i-j ≤ 87
  · exact z27a0x87_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h88 : i-j ≤ 88
  · exact z27a0x88_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h89 : i-j ≤ 89
  · exact z27a0x89_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h90 : i-j ≤ 90
  · exact z27a0x90_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h93 : i-j ≤ 93
  · exact z27a0x91_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h95 : i-j ≤ 95
  · exact z27a0x94_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h100 : i-j ≤ 100
  · exact z27a0x96_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h106 : i-j ≤ 106
  · exact z27a0x101_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h116 : i-j ≤ 116
  · exact z27a0x107_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h124 : i-j ≤ 124
  · exact z27a0x117_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h142 : i-j ≤ 142
  · exact z27a0x125_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  exact z27a0x143_reject hp hs hS hj hJ (by omega) (by omega) hm hn


private def z27a5x60 : Policy := ⟨60,28,13200,33,1213,1089,759,0⟩
private theorem z27a5x60_facts : Facts z27a5x60 := facts (by decide +kernel)
private theorem z27a5x60_r13975 : Region z27a5x60 north43_27_36 27 13975 15375 64 := by decide +kernel
private theorem z27a5x60_r15400 : Region z27a5x60 north43_27_36 27 15400 17275 64 := by decide +kernel

private theorem z27a5x60_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 60 ≤ i-j) (hD : i-j ≤ 64)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 27 8800) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13975 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx15375 : radius s j ≤ 15375
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x60_facts north43_27_36_ok z27a5x60_r13975 hii hi
      hr hx15375
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 60 north43_27_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x60_facts north43_27_36_ok z27a5x60_r15400 hii hi
      (radius_next_step_Edge27 (r:=615) hx15375) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 60 north43_27_36.m hd (by decide +kernel))

private def z27a5x65 : Policy := ⟨65,28,13600,38,1177,1292,912,429⟩
private theorem z27a5x65_facts : Facts z27a5x65 := facts (by decide +kernel)
private theorem z27a5x65_r13975 : Region z27a5x65 north43_27_36 27 13975 15225 69 := by decide +kernel
private theorem z27a5x65_r15250 : Region z27a5x65 north43_27_36 27 15250 17275 69 := by decide +kernel

private theorem z27a5x65_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 65 ≤ i-j) (hD : i-j ≤ 69)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 27 8800) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13975 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx15225 : radius s j ≤ 15225
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x65_facts north43_27_36_ok z27a5x65_r13975 hii hi
      hr hx15225
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 65 north43_27_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x65_facts north43_27_36_ok z27a5x65_r15250 hii hi
      (radius_next_step_Edge27 (r:=609) hx15225) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 65 north43_27_36.m hd (by decide +kernel))

private def z27a5x70 : Policy := ⟨70,28,14800,39,1082,1443,1053,20619⟩
private theorem z27a5x70_facts : Facts z27a5x70 := facts (by decide +kernel)
private theorem z27a5x70_r13975 : Region z27a5x70 north43_27_36 27 13975 14525 75 := by decide +kernel
private theorem z27a5x70_r14550 : Region z27a5x70 north43_27_36 27 14550 15750 75 := by decide +kernel
private theorem z27a5x70_r15775 : Region z27a5x70 north43_27_36 27 15775 17275 75 := by decide +kernel

private theorem z27a5x70_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 70 ≤ i-j) (hD : i-j ≤ 75)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 27 8800) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13975 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx14525 : radius s j ≤ 14525
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x70_facts north43_27_36_ok z27a5x70_r13975 hii hi
      hr hx14525
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 70 north43_27_36.m hd (by decide +kernel))
  by_cases hx15750 : radius s j ≤ 15750
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x70_facts north43_27_36_ok z27a5x70_r14550 hii hi
      (radius_next_step_Edge27 (r:=581) hx14525) hx15750
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 70 north43_27_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x70_facts north43_27_36_ok z27a5x70_r15775 hii hi
      (radius_next_step_Edge27 (r:=630) hx15750) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 70 north43_27_36.m hd (by decide +kernel))

private def z27a5x76 : Policy := ⟨76,28,14800,46,1082,1702,1242,17074⟩
private theorem z27a5x76_facts : Facts z27a5x76 := facts (by decide +kernel)
private theorem z27a5x76_r13975 : Region z27a5x76 north43_27_36 27 13975 14250 80 := by decide +kernel
private theorem z27a5x76_r14275 : Region z27a5x76 north43_27_36 27 14275 14825 80 := by decide +kernel
private theorem z27a5x76_r14850 : Region z27a5x76 north43_27_36 27 14850 15925 80 := by decide +kernel
private theorem z27a5x76_r15950 : Region z27a5x76 north43_27_36 27 15950 17275 80 := by decide +kernel

private theorem z27a5x76_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 76 ≤ i-j) (hD : i-j ≤ 80)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 27 8800) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13975 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx14250 : radius s j ≤ 14250
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x76_facts north43_27_36_ok z27a5x76_r13975 hii hi
      hr hx14250
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 76 north43_27_36.m hd (by decide +kernel))
  by_cases hx14825 : radius s j ≤ 14825
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x76_facts north43_27_36_ok z27a5x76_r14275 hii hi
      (radius_next_step_Edge27 (r:=570) hx14250) hx14825
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 76 north43_27_36.m hd (by decide +kernel))
  by_cases hx15925 : radius s j ≤ 15925
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x76_facts north43_27_36_ok z27a5x76_r14850 hii hi
      (radius_next_step_Edge27 (r:=593) hx14825) hx15925
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 76 north43_27_36.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x76_facts north43_27_36_ok z27a5x76_r15950 hii hi
      (radius_next_step_Edge27 (r:=637) hx15925) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 76 north43_27_36.m hd (by decide +kernel))

private def z27a5x81 : Policy := ⟨81,28,15200,50,1053,1900,1400,29257⟩
private theorem z27a5x81_facts : Facts z27a5x81 := facts (by decide +kernel)
private theorem z27a5x81_r13975 : Region z27a5x81 north44_27_36 27 13975 14225 86 := by decide +kernel
private theorem z27a5x81_r14250 : Region z27a5x81 north44_27_36 27 14250 14700 86 := by decide +kernel
private theorem z27a5x81_r14725 : Region z27a5x81 north44_27_30 27 14725 15675 86 := by decide +kernel
private theorem z27a5x81_r15700 : Region z27a5x81 north44_27_30 27 15700 17275 86 := by decide +kernel

private theorem z27a5x81_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 81 ≤ i-j) (hD : i-j ≤ 86)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 27 8800) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13975 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx14225 : radius s j ≤ 14225
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x81_facts north44_27_36_ok z27a5x81_r13975 hii hi
      hr hx14225
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 81 north44_27_36.m hd (by decide +kernel))
  by_cases hx14700 : radius s j ≤ 14700
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x81_facts north44_27_36_ok z27a5x81_r14250 hii hi
      (radius_next_step_Edge27 (r:=569) hx14225) hx14700
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 81 north44_27_36.m hd (by decide +kernel))
  by_cases hx15675 : radius s j ≤ 15675
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x81_facts north44_27_30_ok z27a5x81_r14725 hii hi
      (radius_next_step_Edge27 (r:=588) hx14700) hx15675
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 81 north44_27_30.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x81_facts north44_27_30_ok z27a5x81_r15700 hii hi
      (radius_next_step_Edge27 (r:=627) hx15675) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 81 north44_27_30.m hd (by decide +kernel))

private def z27a5x87 : Policy := ⟨87,28,16000,53,1000,2120,1590,70849⟩
private theorem z27a5x87_facts : Facts z27a5x87 := facts (by decide +kernel)
private theorem z27a5x87_r13975 : Region z27a5x87 north44_27_30 27 13975 14100 90 := by decide +kernel
private theorem z27a5x87_r14125 : Region z27a5x87 north44_27_30 27 14125 14400 90 := by decide +kernel
private theorem z27a5x87_r14425 : Region z27a5x87 north44_27_30 27 14425 15000 90 := by decide +kernel
private theorem z27a5x87_r15025 : Region z27a5x87 north44_27_30 27 15025 16125 90 := by decide +kernel
private theorem z27a5x87_r16150 : Region z27a5x87 north44_27_30 27 16150 17275 90 := by decide +kernel

private theorem z27a5x87_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 87 ≤ i-j) (hD : i-j ≤ 90)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 27 8800) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13975 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx14100 : radius s j ≤ 14100
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x87_facts north44_27_30_ok z27a5x87_r13975 hii hi
      hr hx14100
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 87 north44_27_30.m hd (by decide +kernel))
  by_cases hx14400 : radius s j ≤ 14400
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x87_facts north44_27_30_ok z27a5x87_r14125 hii hi
      (radius_next_step_Edge27 (r:=564) hx14100) hx14400
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 87 north44_27_30.m hd (by decide +kernel))
  by_cases hx15000 : radius s j ≤ 15000
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x87_facts north44_27_30_ok z27a5x87_r14425 hii hi
      (radius_next_step_Edge27 (r:=576) hx14400) hx15000
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 87 north44_27_30.m hd (by decide +kernel))
  by_cases hx16125 : radius s j ≤ 16125
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x87_facts north44_27_30_ok z27a5x87_r15025 hii hi
      (radius_next_step_Edge27 (r:=600) hx15000) hx16125
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 87 north44_27_30.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x87_facts north44_27_30_ok z27a5x87_r16150 hii hi
      (radius_next_step_Edge27 (r:=645) hx16125) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 87 north44_27_30.m hd (by decide +kernel))

private def z27a5x91 : Policy := ⟨91,28,16800,53,953,2226,1696,142329⟩
private theorem z27a5x91_facts : Facts z27a5x91 := facts (by decide +kernel)
private theorem z27a5x91_r13975 : Region z27a5x91 north44_27_30 27 13975 14100 92 := by decide +kernel
private theorem z27a5x91_r14125 : Region z27a5x91 north44_27_30 27 14125 14375 92 := by decide +kernel
private theorem z27a5x91_r14400 : Region z27a5x91 north44_27_30 27 14400 14900 92 := by decide +kernel
private theorem z27a5x91_r14925 : Region z27a5x91 north44_27_30 27 14925 15825 92 := by decide +kernel
private theorem z27a5x91_r15850 : Region z27a5x91 north44_27_30 27 15850 17275 92 := by decide +kernel

private theorem z27a5x91_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 91 ≤ i-j) (hD : i-j ≤ 92)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 27 8800) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13975 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx14100 : radius s j ≤ 14100
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x91_facts north44_27_30_ok z27a5x91_r13975 hii hi
      hr hx14100
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 91 north44_27_30.m hd (by decide +kernel))
  by_cases hx14375 : radius s j ≤ 14375
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x91_facts north44_27_30_ok z27a5x91_r14125 hii hi
      (radius_next_step_Edge27 (r:=564) hx14100) hx14375
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 91 north44_27_30.m hd (by decide +kernel))
  by_cases hx14900 : radius s j ≤ 14900
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x91_facts north44_27_30_ok z27a5x91_r14400 hii hi
      (radius_next_step_Edge27 (r:=575) hx14375) hx14900
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 91 north44_27_30.m hd (by decide +kernel))
  by_cases hx15825 : radius s j ≤ 15825
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x91_facts north44_27_30_ok z27a5x91_r14925 hii hi
      (radius_next_step_Edge27 (r:=596) hx14900) hx15825
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 91 north44_27_30.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x91_facts north44_27_30_ok z27a5x91_r15850 hii hi
      (radius_next_step_Edge27 (r:=633) hx15825) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 91 north44_27_30.m hd (by decide +kernel))

private def z27a5x93 : Policy := ⟨93,28,17200,53,931,2279,1749,190325⟩
private theorem z27a5x93_facts : Facts z27a5x93 := facts (by decide +kernel)
private theorem z27a5x93_r13975 : Region z27a5x93 north44_27_30 27 13975 14050 93 := by decide +kernel
private theorem z27a5x93_r14075 : Region z27a5x93 north44_27_30 27 14075 14225 93 := by decide +kernel
private theorem z27a5x93_r14250 : Region z27a5x93 north44_27_30 27 14250 14525 93 := by decide +kernel
private theorem z27a5x93_r14550 : Region z27a5x93 north44_27_30 27 14550 15075 93 := by decide +kernel
private theorem z27a5x93_r15100 : Region z27a5x93 north44_27_30 27 15100 16050 93 := by decide +kernel
private theorem z27a5x93_r16075 : Region z27a5x93 north44_27_30 27 16075 17275 93 := by decide +kernel

private theorem z27a5x93_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 93 ≤ i-j) (hD : i-j ≤ 93)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 27 8800) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13975 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx14050 : radius s j ≤ 14050
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x93_facts north44_27_30_ok z27a5x93_r13975 hii hi
      hr hx14050
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 93 north44_27_30.m hd (by decide +kernel))
  by_cases hx14225 : radius s j ≤ 14225
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x93_facts north44_27_30_ok z27a5x93_r14075 hii hi
      (radius_next_step_Edge27 (r:=562) hx14050) hx14225
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 93 north44_27_30.m hd (by decide +kernel))
  by_cases hx14525 : radius s j ≤ 14525
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x93_facts north44_27_30_ok z27a5x93_r14250 hii hi
      (radius_next_step_Edge27 (r:=569) hx14225) hx14525
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 93 north44_27_30.m hd (by decide +kernel))
  by_cases hx15075 : radius s j ≤ 15075
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x93_facts north44_27_30_ok z27a5x93_r14550 hii hi
      (radius_next_step_Edge27 (r:=581) hx14525) hx15075
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 93 north44_27_30.m hd (by decide +kernel))
  by_cases hx16050 : radius s j ≤ 16050
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x93_facts north44_27_30_ok z27a5x93_r15100 hii hi
      (radius_next_step_Edge27 (r:=603) hx15075) hx16050
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 93 north44_27_30.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x93_facts north44_27_30_ok z27a5x93_r16075 hii hi
      (radius_next_step_Edge27 (r:=642) hx16050) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 93 north44_27_30.m hd (by decide +kernel))

private def z27a5x94 : Policy := ⟨94,28,16400,57,976,2337,1767,89904⟩
private theorem z27a5x94_facts : Facts z27a5x94 := facts (by decide +kernel)
private theorem z27a5x94_r13975 : Region z27a5x94 trial45_27_27 27 13975 14150 96 := by decide +kernel
private theorem z27a5x94_r14175 : Region z27a5x94 trial45_27_27 27 14175 14525 96 := by decide +kernel
private theorem z27a5x94_r14550 : Region z27a5x94 trial45_27_27 27 14550 15300 96 := by decide +kernel
private theorem z27a5x94_r15325 : Region z27a5x94 trial45_27_27 27 15325 16875 96 := by decide +kernel
private theorem z27a5x94_r16900 : Region z27a5x94 trial45_27_27 27 16900 17275 96 := by decide +kernel

private theorem z27a5x94_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 94 ≤ i-j) (hD : i-j ≤ 96)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 27 8800) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13975 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx14150 : radius s j ≤ 14150
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x94_facts trial45_27_27_ok z27a5x94_r13975 hii hi
      hr hx14150
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 94 trial45_27_27.m hd (by decide +kernel))
  by_cases hx14525 : radius s j ≤ 14525
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x94_facts trial45_27_27_ok z27a5x94_r14175 hii hi
      (radius_next_step_Edge27 (r:=566) hx14150) hx14525
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 94 trial45_27_27.m hd (by decide +kernel))
  by_cases hx15300 : radius s j ≤ 15300
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x94_facts trial45_27_27_ok z27a5x94_r14550 hii hi
      (radius_next_step_Edge27 (r:=581) hx14525) hx15300
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 94 trial45_27_27.m hd (by decide +kernel))
  by_cases hx16875 : radius s j ≤ 16875
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x94_facts trial45_27_27_ok z27a5x94_r15325 hii hi
      (radius_next_step_Edge27 (r:=612) hx15300) hx16875
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 94 trial45_27_27.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x94_facts trial45_27_27_ok z27a5x94_r16900 hii hi
      (radius_next_step_Edge27 (r:=675) hx16875) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 94 trial45_27_27.m hd (by decide +kernel))

private def z27a5x97 : Policy := ⟨97,28,17200,56,931,2408,1848,170740⟩
private theorem z27a5x97_facts : Facts z27a5x97 := facts (by decide +kernel)
private theorem z27a5x97_r13975 : Region z27a5x97 trial46_27_27 27 13975 14425 100 := by decide +kernel
private theorem z27a5x97_r14450 : Region z27a5x97 trial46_27_27 27 14450 15375 100 := by decide +kernel
private theorem z27a5x97_r15400 : Region z27a5x97 trial46_27_27 27 15400 17275 100 := by decide +kernel

private theorem z27a5x97_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 97 ≤ i-j) (hD : i-j ≤ 100)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 27 8800) : False := by
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 13975 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx14425 : radius s j ≤ 14425
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x97_facts trial46_27_27_ok z27a5x97_r13975 hii hi
      hr hx14425
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 97 trial46_27_27.m hd (by decide +kernel))
  by_cases hx15375 : radius s j ≤ 15375
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x97_facts trial46_27_27_ok z27a5x97_r14450 hii hi
      (radius_next_step_Edge27 (r:=577) hx14425) hx15375
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 97 trial46_27_27.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x97_facts trial46_27_27_ok z27a5x97_r15400 hii hi
      (radius_next_step_Edge27 (r:=615) hx15375) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 97 trial46_27_27.m hd (by decide +kernel))

private def z27a5x101 : Policy := ⟨101,28,17200,59,931,2537,1947,154306⟩
private theorem z27a5x101_facts : Facts z27a5x101 := facts (by decide +kernel)
private theorem z27a5x101_r14000 : Region z27a5x101 brief48_27_24 27 14000 14675 107 := by decide +kernel
private theorem z27a5x101_r14700 : Region z27a5x101 brief48_27_24 27 14700 16225 107 := by decide +kernel
private theorem z27a5x101_r16250 : Region z27a5x101 brief48_27_24 27 16250 17275 107 := by decide +kernel

private theorem z27a5x101_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 101 ≤ i-j) (hD : i-j ≤ 107)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 27 8800) : False := by
  have hj' : 110 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 14000 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx14675 : radius s j ≤ 14675
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x101_facts brief48_27_24_ok z27a5x101_r14000 hii hi
      hr hx14675
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 101 brief48_27_24.m hd (by decide +kernel))
  by_cases hx16225 : radius s j ≤ 16225
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x101_facts brief48_27_24_ok z27a5x101_r14700 hii hi
      (radius_next_step_Edge27 (r:=587) hx14675) hx16225
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 101 brief48_27_24.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x101_facts brief48_27_24_ok z27a5x101_r16250 hii hi
      (radius_next_step_Edge27 (r:=649) hx16225) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 101 brief48_27_24.m hd (by decide +kernel))

private def z27a5x108 : Policy := ⟨108,28,17600,62,910,2728,2108,178050⟩
private theorem z27a5x108_facts : Facts z27a5x108 := facts (by decide +kernel)
private theorem z27a5x108_r14150 : Region z27a5x108 lower51_29 27 14150 15475 114 := by decide +kernel
private theorem z27a5x108_r15500 : Region z27a5x108 lower51_29 27 15500 17275 114 := by decide +kernel

private theorem z27a5x108_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 108 ≤ i-j) (hD : i-j ≤ 114)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 27 8800) : False := by
  have hj' : 116 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 116 by omega) (show j+1 ≤ 116 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 14150 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx15475 : radius s j ≤ 15475
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x108_facts lower51_29_ok z27a5x108_r14150 hii hi
      hr hx15475
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 108 lower51_29.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x108_facts lower51_29_ok z27a5x108_r15500 hii hi
      (radius_next_step_Edge27 (r:=619) hx15475) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 108 lower51_29.m hd (by decide +kernel))

private def z27a5x115 : Policy := ⟨115,28,18000,65,889,2925,2275,202214⟩
private theorem z27a5x115_facts : Facts z27a5x115 := facts (by decide +kernel)
private theorem z27a5x115_r14325 : Region z27a5x115 high990 27 14325 15325 127 := by decide +kernel
private theorem z27a5x115_r15350 : Region z27a5x115 high990 27 15350 17275 127 := by decide +kernel

private theorem z27a5x115_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 115 ≤ i-j) (hD : i-j ≤ 127)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 27 8800) : False := by
  have hj' : 123 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 123 by omega) (show j+1 ≤ 123 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 14325 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx15325 : radius s j ≤ 15325
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x115_facts high990_ok z27a5x115_r14325 hii hi
      hr hx15325
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 115 high990.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x115_facts high990_ok z27a5x115_r15350 hii hi
      (radius_next_step_Edge27 (r:=613) hx15325) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 115 high990.m hd (by decide +kernel))

private def z27a5x128 : Policy := ⟨128,28,18000,75,889,3375,2625,156670⟩
private theorem z27a5x128_facts : Facts z27a5x128 := facts (by decide +kernel)
private theorem z27a5x128_r14625 : Region z27a5x128 lower60_30 27 14625 15350 145 := by decide +kernel
private theorem z27a5x128_r15375 : Region z27a5x128 lower60_30 27 15375 16850 145 := by decide +kernel
private theorem z27a5x128_r16875 : Region z27a5x128 lower60_30 27 16875 17275 145 := by decide +kernel

private theorem z27a5x128_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 128 ≤ i-j) (hD : i-j ≤ 145)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 27 8800) : False := by
  have hj' : 135 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 135 by omega) (show j+1 ≤ 135 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 14625 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  by_cases hx15350 : radius s j ≤ 15350
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x128_facts lower60_30_ok z27a5x128_r14625 hii hi
      hr hx15350
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 128 lower60_30.m hd (by decide +kernel))
  by_cases hx16850 : radius s j ≤ 16850
  · exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x128_facts lower60_30_ok z27a5x128_r15375 hii hi
      (radius_next_step_Edge27 (r:=614) hx15350) hx16850
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 128 lower60_30.m hd (by decide +kernel))
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x128_facts lower60_30_ok z27a5x128_r16875 hii hi
      (radius_next_step_Edge27 (r:=674) hx16850) hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 128 lower60_30.m hd (by decide +kernel))

private def z27a5x146 : Policy := ⟨146,28,18800,83,852,3901,3071,187896⟩
private theorem z27a5x146_facts : Facts z27a5x146 := facts (by decide +kernel)
private theorem z27a5x146_r15050 : Region z27a5x146 high992 27 15050 17275 165 := by decide +kernel

private theorem z27a5x146_reject (hp : p.σ=5) (_hs : 5 ≤ s) (hS : s < 12)
    (_hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 146 ≤ i-j) (hD : i-j ≤ 165)
    (_hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 27 8800) : False := by
  have hj' : 152 ≤ j := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul hd hd
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 152 by omega) (show j+1 ≤ 152 by omega)
    omega
  have hi : i ≤ 416 := by omega
  have hii : j+2 ≤ i := by omega
  have hr : 15050 ≤ radius s j := by unfold radius;omega
  have hR : radius s j ≤ 17275 := by unfold radius;omega
  exact reject (s:=s) (i:=i) (j:=j) (k:=27) hp z27a5x146_facts high992_ok z27a5x146_r15050 hii hi
      hr hR
      hd hD (by decide) (by decide +kernel) (by decide +kernel)
      (hn 146 high992.m hd (by decide +kernel))

theorem zone27x5 (hp : p.σ=5) (hs : 5 ≤ s) (hS : s < 12)
    (hj : 109 ≤ j) (hJ : j ≤ 181) (hd : 60 ≤ i-j) (hD : i-j ≤ 165)
    (hm : 400*27+(i-j)*(i-j)<8800+(j+1)*(j+1))
    (hn : Fund p s i j 27 8800) : False := by
  by_cases h64 : i-j ≤ 64
  · exact z27a5x60_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h69 : i-j ≤ 69
  · exact z27a5x65_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h75 : i-j ≤ 75
  · exact z27a5x70_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h80 : i-j ≤ 80
  · exact z27a5x76_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h86 : i-j ≤ 86
  · exact z27a5x81_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h90 : i-j ≤ 90
  · exact z27a5x87_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h92 : i-j ≤ 92
  · exact z27a5x91_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h93 : i-j ≤ 93
  · exact z27a5x93_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h96 : i-j ≤ 96
  · exact z27a5x94_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h100 : i-j ≤ 100
  · exact z27a5x97_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h107 : i-j ≤ 107
  · exact z27a5x101_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h114 : i-j ≤ 114
  · exact z27a5x108_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h127 : i-j ≤ 127
  · exact z27a5x115_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  by_cases h145 : i-j ≤ 145
  · exact z27a5x128_reject hp hs hS hj hJ (by omega) (by omega) hm hn
  exact z27a5x146_reject hp hs hS hj hJ (by omega) (by omega) hm hn

open FineGate.Force.Curved.CutBills

/-- The narrowed jump information is consumed separately at and above the cut q=3. -/
theorem exclude_early {T : ℝ → ℝ} {t x q U : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t x)
    (ho : Reach T (R (p.fit T)) x q)
    (hc : Candidate T (R (p.fit T)) x q U) (ha : x ∈ Ico (10:ℝ) 13)
    (hm : Marked.ThreeBounds (R (p.fit T)) x)
    (hr : R (p.fit T) U ∈ Ico (0.27:ℝ) 0.29)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hu : q < goal x (R (p.fit T) x))
    (hl : q ≤ 3 → 4.4 ≤ U-leftSignal T (x+q))
    (hg : 4.3 ≤ U-leftSignal T (x+q)) (hD : 1.5 ≤ U-(x+q)) : False := by
  have hq' : 1.2 < q := by linarith only [hq.1]
  let s := ⌊4*(x-10)⌋₊
  have he : x ∈ Icc (centerLo s) (centerHi s) := by
    have h := Nat.floor_le (show 0 ≤ 4*(x-10) by linarith only [ha.1])
    have h' := Nat.lt_floor_add_one (4*(x-10))
    unfold centerHi centerLo s
    constructor <;> linarith only [h,h']
  have hS : s < 12 := by
    have h := he.1
    unfold centerLo at h
    exact_mod_cast (show (s:ℝ) < 12 by linarith only [h,ha.2])
  have h₄ : s < 40 ↔ x < 20 := iff_of_true (by omega) (by linarith only [ha.2])
  have h₆ : s < 60 ↔ x < 25 := iff_of_true (by omega) (by linarith only [ha.2])
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq' hu
  obtain ⟨m,M,β,ξ,c,hc'⟩ := band_select hi he.2
  have hrow := row_code hc' h₄ h₆
  have hn := necessary ht hp hk hi ho (by omega : s < 124) he hc' h₆
    hm hq' hu hc hh (next:=false) (by simp)
  have hv := hh.vCell
  unfold floorV at hv
  have hkl : 27 ≤ k := by
    have h : (26:ℝ) < k := by linarith only [hr.1,hv.2]
    have h' : 26 < k := by exact_mod_cast h
    omega
  have hku : k < 29 := by
    exact_mod_cast (show (k:ℝ) < 29 by linarith only [hr.2,hv.1])
  obtain ⟨_,hJ,hd,hU,_⟩ := early_limits hp hrow (by omega) hkl hn
  have hj : 109 ≤ j := by
    have h := hh.qCell.2
    unfold node at h
    have h' : 108 < j := by exact_mod_cast (show (108:ℝ) < j by linarith only [h,hq.1])
    omega
  have hd' : 60 ≤ i-j := by
    have h := hh.dCell.2
    unfold floorD node at h
    have h' : j + 59 < i := by
      exact_mod_cast (show (j:ℝ)+59 < i by linarith only [h,hD])
    omega
  rcases lt_or_ge s 5 with hs|hs
  · have hx : |x| ≤ 11.40 := by
      rw [abs_of_nonneg (by linarith only [ha.1] : (0:ℝ) ≤ x)]
      have h := he.2
      unfold centerHi centerLo at h
      linarith only [h,show (s:ℝ) ≤ 4 by exact_mod_cast (show s ≤ 4 by omega)]
    have hC : R (p.fit T) x < ((6400:ℕ):ℝ)/40000 := by
      norm_num
      linarith only [hm.1 hx]
    obtain ⟨hz,hb⟩ := fund ht hp hk hi ho hc he hh (by omega) hC hg hl
    rcases show k=27 ∨ k=28 by omega with h|h
    · subst k
      exact zone27x0 hp (by omega) hs hj hJ hd' (by omega) hz hb
    subst k
    exact zone28x0 hp (by omega) hs hj hJ hd' (by omega) hz hb
  have hC : R (p.fit T) x < ((8800:ℕ):ℝ)/40000 := by
    norm_num
    linarith only [hi.risk]
  obtain ⟨hz,hb⟩ := fund ht hp hk hi ho hc he hh (by omega) hC hg hl
  rcases show k=27 ∨ k=28 by omega with h|h
  · subst k
    exact zone27x5 hp hs hS hj hJ hd' (by omega) hz hb
  subst k
  exact zone28x5 hp hs hS hj hJ hd' (by omega) hz hb

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsCredit
end

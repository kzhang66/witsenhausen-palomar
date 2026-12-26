/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Mean
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.V14GateSum
public import WitsBenchmark.V14SavingOuterAmount
public import WitsBenchmark.V14SavingOuterFineSum
public import WitsBenchmark.V14SavingOuterFinish

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Rows60RayCap
set_option maxHeartbeats 6800000
set_option maxRecDepth 25000

def thousand (x : F) := 1000*x.top/x.bot
def root (x : F) := Nat.sqrt (1000000*x.top/x.bot)

/-- Round up after scaling. The strict inequality is also valid at exact
integer points. -/
theorem round_up (x : F) : x.val < pt (thousand x + 1) := by
  have hn : 1000*x.top < (thousand x+1)*x.bot :=
    (Nat.div_lt_iff_lt_mul x.pos).mp (Nat.lt_succ_self _)
  have h := Nat.cast_lt (α:=ℝ) |>.mpr hn
  push_cast at h
  rw [F.val,pt,div_lt_div_iff₀ (bottom_pos x) (by norm_num)]
  push_cast
  linarith only [h]

open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
variable {p : Parameters} {r y t : ℕ} {u : ℝ}
private theorem pt_mono (hy : y ≤ t) : pt y ≤ pt t :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr hy) (by norm_num)

theorem right_order (hp : p.σ=5) (hy : y ≤ t) :
    rightEffort p (pt r) (pt t) ≤ rightEffort p (pt r) (pt y) := by
  have hn : 0 ≤ pt y := by unfold pt;positivity
  have ht := pt_mono hy
  unfold rightEffort
  dsimp only
  rw [←trial_right hp _ hn,←trial_right hp _ (hn.trans ht)]
  apply cond_le (right_integrable p (pt r) (pt t)) (right_integrable p (pt r) (pt y))
  intro x
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_left ht _) le_rfl) _

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Rows60RayCap
end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Rapid
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
open Calc.Rows60RayCap (thousand round_up)
set_option maxHeartbeats 7200000
set_option maxRecDepth 26000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k r d a b u h C : ℕ} {next : Bool}

def radius (s j : ℕ) := 10000+250*s+25*j
def width (i j : ℕ) := 25*(i-j)
def extra (q : Quote) (d : ℕ) := Nat.sqrt (d^2+250000*(q.k+1)+25)+1-d
def shift (d a : ℕ) := 250*((d+a-50)/250)
def leftRate (r : ℕ) := thousand (Calc.hiH r)+1-r
def rightRate (r : ℕ) := thousand (Calc.loH (r+275))
def rightCost (r d a : ℕ) := thousand (Calc.charge r (r+shift d a))+1

def Strict (q : Quote) (k r d a u h C : ℕ) : Prop :=
  1000000*k*q.l + 100000000*q.p +
    Saving.Hard.Price.scale*(200*q.j*(d+r+300)+2500*q.j^2+8*(a+10)*u+20000*C) <
  1000000*k*Saving.Hard.Price.scale + Saving.Hard.Price.scale*(200*q.j*h)

def Hit (q : Quote) (next : Bool) (s i j k a : ℕ) : Prop :=
  let r := radius s j
  let d := width i j
  35 ≤ q.m ∧ 20*q.m ≤ FineGate.Force.spanGap i j ∧ j ≤ i ∧ i ≤ 416 ∧
  k ≤ q.k ∧ (next → k < 35) ∧
  50 ≤ d+a ∧ d+a ≤ 8000 ∧ 250000*(q.k+1)+25+d^2 ≤ (d+a)^2 ∧
  Strict q k r d a (leftRate r) (rightRate r) (rightCost r d a)

instance (q : Quote) (next : Bool) (s i j k a : ℕ) : Decidable (Hit q next s i j k a) := by
  unfold Hit Strict
  infer_instance

theorem scalar (hm : Strict q k r d a u h C) :
    0 < (1-asDyadic q.l)*floorV k-asDyadic q.p-
      0.08*((q.j:ℝ)/40)*(pt d+0.025-(pt h-pt (r+275)))-
      0.04*((q.j:ℝ)/40)^2-(0.08*(pt a+0.01)*pt u+0.20*pt C) := by
  have hn := Nat.cast_lt (α:=ℝ) |>.mpr hm
  unfold asDyadic floorV pt
  norm_num [Saving.Hard.Price.scale] at hn
  push_cast
  linarith only [hn]

theorem round_down (x : Calc.F) : pt (thousand x) ≤ x.val := by
  have hn : thousand x*x.bot ≤ 1000*x.top := Nat.div_mul_le_self _ _
  have he := Nat.cast_le (α:=ℝ) |>.mpr hn
  push_cast at he
  rw [pt,Calc.F.val,div_le_div_iff₀ (by norm_num) (Calc.bottom_pos x)]
  linarith only [he]

theorem rate_left (hp : p.σ=5) (hr : 0 < r) :
    Calc.rate p (pt r)-pt r ≤ pt (leftRate r) := by
  have hh := (Calc.high_rate hp hr).trans (round_up _).le
  have hs : thousand (Calc.hiH r)+1 ≤ leftRate r+r := by unfold leftRate;omega
  have he : pt (thousand (Calc.hiH r)+1) ≤ pt (leftRate r+r) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (by norm_num)
  rw [Calc.sum_val (leftRate r) r] at he
  linarith only [hh,he]

theorem rate_right (hp : p.σ=5) (r : ℕ) :
    pt (rightRate r) ≤ Calc.rate p (pt (r+275)) :=
  (round_down _).trans (Calc.low_rate hp (by omega))

theorem tail_price (hp : p.σ=5) (hr : 0 < r) (hh : 50 ≤ d+a) :
    rightEffort p (pt r) (pt d+pt a-0.05) ≤ pt (rightCost r d a) := by
  have hs : shift d a ≤ d+a-50 := by
    unfold shift
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  rw [←Calc.sum_val,show (0.05:ℝ)=pt 50 by norm_num [pt],←Calc.delta_val hh]
  exact (Calc.Rows60RayCap.right_order hp hs).trans
    ((Calc.charge_upper hp hr (Nat.le_add_right _ _) (Calc.sum_val r (shift d a)).symm).trans
      (round_up _).le)

theorem average_bound (hp : p.σ=5) (hr : 0 < r) (hk : k ≤ q.k) (hk' : k < 160)
    (hh : 50 ≤ d+a) (hl : d+a ≤ 8000)
    (he : 250000*(q.k+1)+25+d^2 ≤ (d+a)^2) (next : Bool) :
    Saving.Aupper p (pt r) (floorV k+0.01)
      (savedCeil next (floorV k+0.01) (pt d) (costs (floorV k+0.01) (pt d))) ≤
    0.08*(pt a+0.01)*pt (leftRate r) + 0.20*pt (rightCost r d a) := by
  have hh' := Nat.cast_le (α:=ℝ) |>.mpr hh
  have hl' := Nat.cast_le (α:=ℝ) |>.mpr hl
  have he' := Nat.cast_le (α:=ℝ) |>.mpr he
  have hv := Nat.cast_le (α:=ℝ) |>.mpr hk
  have hv' := Nat.cast_le (α:=ℝ) |>.mpr (show k ≤ 159 by omega)
  push_cast at hh' hl' he' hv'
  have h₁ : pt d+pt a ≤ 8 := by unfold pt;linarith only [hl']
  have h₂ : 0.05 ≤ pt d+pt a := by unfold pt;linarith only [hh']
  have h₃ : floorV k+0.01 ≤ 1.60 := by unfold floorV;linarith only [hv']
  have h₄ : floorV k+0.01+0.000001 ≤ price (pt d) (pt a) := by
    unfold price pt floorV
    linarith only [he',hv]
  have h₅ : pt a ≤ 8 := by linarith only [h₁,show 0 ≤ pt d by unfold pt;positivity]
  exact (average hp (by unfold pt;positivity) h₅ h₁ h₂ h₃ h₄ next (pt r)).trans
    (add_le_add
      (mul_le_mul_of_nonneg_left (rate_left hp hr) (by unfold pt;positivity))
      (mul_le_mul_of_nonneg_left (tail_price hp hr hh) (by norm_num)))

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Rapid

end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Rapid
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
set_option maxHeartbeats 8500000
set_option maxRecDepth 26000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k r d a : ℕ} {next : Bool}
variable {m L β ξ c y w : ℝ}

theorem reject (hp : p.σ=5) (hq : Good q) (hh : Hit q next s i j k a) :
    ¬Necessary p next s i j k m L β ξ c y w := by
  intro hn
  obtain ⟨hm,hg,hij,hi,hk,hk',hl,hu,hpr,hfi⟩ := hh
  obtain ⟨_,hi',_,_,hj',hk₀⟩ := hn.indices
  have hg' : (q.m:ℝ)/10 ≤ gapFloor i j := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hg
    push_cast at hx
    apply le_trans _ (FineGate.Force.span_lower hi' hj')
    linarith only [hx]
  have h₁ : 3.5 ≤ gapFloor i j := by
    have hx : (35:ℝ) ≤ q.m := by exact_mod_cast hm
    linarith only [hx,hg']
  have h₂ : gapFloor i j ≤ 10.4 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    have hy : 0 ≤ slopeEdge j := by unfold slopeEdge Saving.Near.rate;split <;> norm_num
    have hz := mul_nonneg hy (show 0 ≤ node j+0.025 by unfold node;positivity)
    unfold gapFloor
    have hi'' : node i ≤ 10.4 := by unfold node;linarith only [hx]
    linarith only [hz,hi'']
  have h₃ : floorV k+0.01 ≤ ((q.k:ℝ)+1)/100 := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hk
    unfold floorV
    linarith only [hx]
  have h₄ : floorV k+0.01 ≤ 1.6 := by
    have hx : (k:ℝ) ≤ 159 := by exact_mod_cast (show k≤159 by omega)
    unfold floorV
    linarith only [hx]
  have h₅ : next → floorV k+0.01 ≤ 0.35 := by
    intro he
    have hx : (k:ℝ) ≤ 34 := by exact_mod_cast (show k≤34 from Nat.le_of_lt_succ (hk' he))
    unfold floorV
    linarith only [hx]
  have hd₁ : 0 ≤ floorD i j := by
    unfold floorD node
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by norm_num))
  have hd₂ : floorD i j+0.025 ≤ 32 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    unfold floorD node
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) j]
  have hd : floorD i j = pt (width i j) := by
    unfold floorD node pt width
    rw [Nat.cast_mul,Nat.cast_sub hij]
    push_cast
    ring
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
  have hlim := (hn.saving hd₁ hd₂ h₅ _ (valid next h₄ _ _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hd,hr,hr'] at hlim
  have hav := average_bound (p:=p) (r:=radius s j) (d:=width i j) (a:=a) hp
    (by unfold radius;omega) hk hk₀ hl hu hpr next
  have hh := mul_le_mul_of_nonneg_left (rate_right hp (radius s j))
    (show 0 ≤ 0.08*((q.j:ℝ)/40) by positivity)
  unfold Calc.rate at hh
  linarith only [hlim,hav,hh,hpay,scalar hfi]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Rapid

open Wits.Gaussian.V14.Geo.OuterTrial.Gain

end


/-! A single gain comparison spanning a full rectangle of center and
displacement indices. Decrease in the mean excess and the right
quadratic effort permits testing only the endpoints. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Rapid
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
set_option maxHeartbeats 18000000
set_option maxRecDepth 46000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k K r R d D a : ℕ} {next : Bool}
variable {m L β ξ c y w : ℝ}

theorem mean_order (hp : p.σ=5) {x z : ℝ} (h : x ≤ z) :
    Calc.rate p z - z ≤ Calc.rate p x - x := by
  have hm (u : ℝ) : (∫ t, t-u ∂ProbabilityTheory.cond p.source (Ioi u)) = Calc.rate p u-u := by
    rw [conditional_formula,Rows60Second.moment hp]
    unfold Rows60Second.late
    rw [div_self (tpos p u).ne',mul_one]
  rw [←hm,←hm]
  exact cond_increase (f:=fun t => t) hp h monotone_id
    ((Rows60Second.id_int p).sub (integrable_const x)) ((Rows60Second.id_int p).sub (integrable_const z))

theorem price_order (hp : p.σ=5) {x z u v : ℝ} (h : x ≤ z) (hu : 0 ≤ u) (hv : u ≤ v) :
    rightEffort p z v ≤ rightEffort p x u := by
  have hz : (∫ t, rightPiece v (t-z) ∂ProbabilityTheory.cond p.source (Ioi z)) = rightEffort p z v :=
    trial_right hp z (hu.trans hv)
  have hx : (∫ t, rightPiece u (t-x) ∂ProbabilityTheory.cond p.source (Ioi x)) = rightEffort p x u :=
    trial_right hp x hu
  rw [←hz,←hx]
  refine le_trans ?_ (cond_increase hp h (rightUp u)
    (right_integrable p x u) (right_integrable p z u))
  exact cond_le (right_integrable p z v) (right_integrable p z u) fun t =>
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_left hv _) le_rfl) 2

private theorem pt_le {a b : ℕ} (h : a ≤ b) : pt a ≤ pt b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

/-- The trial substitute a is in units of one thousandth. -/
def Band (q : Quote) (K r R d D a : ℕ) : Prop :=
  35 ≤ q.m ∧ 0 < r ∧ 50 ≤ d+a ∧ D+a ≤ 8000 ∧ 250000*(q.k+1)+25+d^2 ≤ (d+a)^2 ∧
  Strict q K R D a (leftRate r) (rightRate R) (rightCost r d a)

instance (q : Quote) (K r R d D a : ℕ) : Decidable (Band q K r R d D a) := by
  unfold Band Strict
  infer_instance

theorem band_mean (hp : p.σ=5) (h : Band q K r R d D a) {ρ δ : ℕ}
    (hr : r ≤ ρ) (hd : d ≤ δ) (hu : δ ≤ D) (hk : k ≤ q.k) (hk' : k < 160) (next : Bool) :
    Saving.Aupper p (pt ρ) (floorV k+0.01)
      (savedCeil next (floorV k+0.01) (pt δ) (costs (floorV k+0.01) (pt δ))) ≤
    0.08*(pt a+0.01)*pt (leftRate r) + 0.20*pt (rightCost r d a) := by
  obtain ⟨_,hr₀,hl,hD,he,_⟩ := h
  have hh' := Nat.cast_le (α:=ℝ) |>.mpr hl
  have hl' := Nat.cast_le (α:=ℝ) |>.mpr (show δ+a ≤ 8000 by omega)
  have he' := Nat.cast_le (α:=ℝ) |>.mpr he
  have hv := Nat.cast_le (α:=ℝ) |>.mpr hk
  have hv' := Nat.cast_le (α:=ℝ) |>.mpr (show k ≤ 159 by omega)
  push_cast at hh' hl' he' hv'
  have h₁ : pt δ+pt a ≤ 8 := by unfold pt;linarith only [hl']
  have h₂ : 0.05 ≤ pt d+pt a := by unfold pt;linarith only [hh']
  have h₃ : floorV k+0.01 ≤ 1.60 := by unfold floorV;linarith only [hv']
  have h₄ : floorV k+0.01+0.000001 ≤ price (pt d) (pt a) := by
    unfold price pt floorV
    linarith only [he',hv]
  have h₅ : pt a ≤ 8 := by linarith only [h₁,show 0 ≤ pt δ by unfold pt;positivity]
  have hd₁ := pt_le hd
  have h₂' := h₂.trans (add_le_add hd₁ le_rfl)
  have h₄' : floorV k+0.01+0.000001 ≤ price (pt δ) (pt a) :=
    h₄.trans (mul_le_mul_of_nonneg_left (by linarith only [hd₁]) (by unfold pt;positivity))
  have hy := (mean_order hp (pt_le hr)).trans (rate_left hp hr₀)
  have hx := (price_order hp (pt_le hr) (sub_nonneg.mpr h₂)
    (by linarith only [hd₁] : pt d+pt a-0.05 ≤ pt δ+pt a-0.05)).trans
    (tail_price hp hr₀ hl)
  exact (average hp (by unfold pt;positivity) h₅ h₁ h₂' h₃ h₄' next (pt ρ)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hy (by unfold pt;positivity))
      (mul_le_mul_of_nonneg_left hx (by norm_num)))

theorem exclude (hp : p.σ=5) (hq : Good q) (h : Band q K r R d D a)
    (hg : 20*q.m ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hi : i ≤ 416)
    (hr₁ : r ≤ radius s j) (hr₂ : radius s j ≤ R)
    (hlo : d ≤ width i j) (hhi : width i j ≤ D)
    (hk₁ : K ≤ k) (hk : k ≤ q.k) (hk' : next → k < 35) :
    ¬Necessary p next s i j k m L β ξ c y w := by
  intro hn
  have hm := h.1
  obtain ⟨_,hi',_,_,hj',hk₀⟩ := hn.indices
  have hg' : (q.m:ℝ)/10 ≤ gapFloor i j := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hg
    push_cast at hx
    apply le_trans _ (FineGate.Force.span_lower hi' hj')
    linarith only [hx]
  have h₁ : 3.5 ≤ gapFloor i j := by
    have hx : (35:ℝ) ≤ q.m := by exact_mod_cast hm
    linarith only [hx,hg']
  have h₂ : gapFloor i j ≤ 10.4 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    have hy : 0 ≤ slopeEdge j := by unfold slopeEdge Saving.Near.rate;split <;> norm_num
    have hz := mul_nonneg hy (show 0 ≤ node j+0.025 by unfold node;positivity)
    unfold gapFloor
    have hi'' : node i ≤ 10.4 := by unfold node;linarith only [hx]
    linarith only [hz,hi'']
  have h₃ : floorV k+0.01 ≤ ((q.k:ℝ)+1)/100 := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hk
    unfold floorV
    linarith only [hx]
  have h₄ : floorV k+0.01 ≤ 1.6 := by
    have hx : (k:ℝ) ≤ 159 := by exact_mod_cast (show k≤159 by omega)
    unfold floorV
    linarith only [hx]
  have h₅ : next → floorV k+0.01 ≤ 0.35 := by
    intro he
    have hx : (k:ℝ) ≤ 34 := by exact_mod_cast (show k≤34 from Nat.le_of_lt_succ (hk' he))
    unfold floorV
    linarith only [hx]
  have hd₁ : 0 ≤ floorD i j := by
    unfold floorD node
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by norm_num))
  have hd₂ : floorD i j+0.025 ≤ 32 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    unfold floorD node
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) j]
  have hd : floorD i j = pt (width i j) := by
    unfold floorD node pt width
    rw [Nat.cast_mul,Nat.cast_sub hij]
    push_cast
    ring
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
  have hlim := (hn.saving hd₁ hd₂ h₅ _ (valid next h₄ _ _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hd,hr,hr'] at hlim
  have hav := band_mean hp h hr₁ hlo hhi hk hk₀ next
  have hu := mean_order hp (pt_le (Nat.add_le_add_right hr₂ 275))
  have hs := (sub_le_sub_left (rate_right hp R) 0)
  have hd₃ := pt_le hhi
  have hm₁ : pt (width i j)+0.025-(Calc.rate p (pt (radius s j+275))-pt (radius s j+275)) ≤
      pt D+0.025-(pt (rightRate R)-pt (R+275)) := by
    linarith only [hd₃,hu,hs]
  have ho := mul_le_mul_of_nonneg_left hm₁
    (show 0 ≤ 0.08*((q.j:ℝ)/40) by positivity)
  have hv := mul_le_mul_of_nonneg_left
    (show floorV K ≤ floorV k from div_le_div_of_nonneg_right (Nat.cast_le.mpr hk₁) (by norm_num))
    (sub_nonneg.mpr hb₃)
  unfold Calc.rate at ho
  linarith only [hlim,hav,ho,hpay,hv,scalar h.2.2.2.2.2]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Rapid

open Wits.Gaussian.V14.Geo.OuterTrial.Gain

end

/-! Rectangular gain tests for first pass, valid on the full first-grid range. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Rapid.FirstGrid
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
open Calc.Rows60RayCap (thousand round_up)
set_option maxHeartbeats 24000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k K r R d D u h C E : ℕ} {b : Early.Band}
variable {m L β ξ c y w : ℝ}

def firstCost (r : ℕ) := thousand (Calc.charge r r)+1
def lastCost (r : ℕ) := thousand (Calc.charge r (r+8000))+1

def Strict (b : Early.Band) (q : Quote) (k r d u h C E : ℕ) : Prop :=
  1000000*k*q.l + 100000000*q.p +
    Saving.Hard.Price.scale*(200*q.j*(d+r+300)+2500*q.j^2+80*u+
      b.Q*E+(b.B+9)/10+2500+10000*C) <
  1000000*k*Saving.Hard.Price.scale + Saving.Hard.Price.scale*(200*q.j*h)

def Region (b : Early.Band) (q : Quote) (K r R D : ℕ) : Prop :=
  35 ≤ q.m ∧ 0 < r ∧ 2000 ≤ b.Q ∧
  Strict b q K R (25*D) (leftRate r) (rightRate R) (lastCost r) (firstCost r)

instance (b : Early.Band) (q : Quote) (K r R D : ℕ) : Decidable (Region b q K r R D) := by
  unfold Region Strict
  infer_instance

private theorem pt_mono {a b : ℕ} (h : a ≤ b) : pt a ≤ pt b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem first_cost (hp : p.σ=5) (hr : 0 < r) :
    rightEffort p (pt r) 0 ≤ pt (firstCost r) :=
  (Calc.charge_upper hp hr le_rfl (add_zero (pt r))).trans (round_up _).le

theorem scalar (hm : Strict b q k r d u h C E) :
    0 < (1-asDyadic q.l)*floorV k-asDyadic q.p-
      0.08*((q.j:ℝ)/40)*(pt d+0.025-(pt h-pt (r+275)))-
      0.04*((q.j:ℝ)/40)^2-
      (0.0008*pt u+Early.quad b*pt E+(Early.slack b+0.000025)+0.10*pt C) := by
  have hn := Nat.cast_lt (α:=ℝ) |>.mpr hm
  have hx := Nat.cast_le (α:=ℝ) |>.mpr (show b.B ≤ 10*((b.B+9)/10) by omega)
  unfold asDyadic floorV pt Early.slack Early.quad
  norm_num [Saving.Hard.Price.scale] at hn
  push_cast at hx ⊢
  linarith only [hn,hx]

theorem last_cost (hp : p.σ=5) (hr : 0 < r) :
    rightEffort p (pt r) 8 ≤ pt (lastCost r) :=
  (Calc.charge_upper hp hr (Nat.le_add_right r 8000)
    (show pt r+8=pt (r+8000) by unfold pt;push_cast;ring)).trans (round_up _).le

theorem uniform (hp : p.σ=5) (hr : 0 < r) (hR : r ≤ R)
    (hb : Early.Paid b) (hq : 2000 ≤ b.Q) (hd : b.L ≤ d) (hd' : 2 ≤ d) (hk : k < b.K) :
    Saving.Aupper p (pt R) (((k:ℝ)+1)/100) (savedCeil false (((k:ℝ)+1)/100)
      ((d:ℝ)/40) (Early.costs b)) ≤
      0.0008*pt (leftRate r)+Early.quad b*pt (firstCost r)+(Early.slack b+0.000025)+
        0.10*pt (lastCost r) := by
  have hy := (mean_order hp (pt_mono hR)).trans (rate_left hp hr)
  have he := (price_order hp (pt_mono hR) le_rfl le_rfl).trans (first_cost hp hr)
  have hx := (price_order hp (pt_mono hR) (by norm_num : (0:ℝ) ≤ 8) le_rfl).trans
    (last_cost hp hr)
  exact (Early.Rows60Extras.average hp hb hq hd hd' hk false (pt R)).trans
    (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hy (by norm_num))
      (mul_le_mul_of_nonneg_left he (by unfold Early.quad;positivity)))
      le_rfl) (mul_le_mul_of_nonneg_left hx (by norm_num)))

theorem reject (hp : p.σ=5) (hb : Early.Paid b) (hq : Good q) (h : Region b q K r R D)
    (hg : 20*q.m ≤ FineGate.Force.spanGap i j) (hij : j+2 ≤ i) (hi : i ≤ 416)
    (hr₁ : r ≤ radius s j) (hr₂ : radius s j ≤ R)
    (hlo : b.L ≤ i-j) (hhi : i-j ≤ D)
    (hk₁ : K ≤ k) (hk : k ≤ q.k) (hpr : k < b.K) :
    ¬Necessary p false s i j k m L β ξ c y w := by
  intro hn
  obtain ⟨hm,hr₀,hc,ht⟩ := h
  have hij' : j ≤ i := by omega
  obtain ⟨_,hi',_,_,hj',_⟩ := hn.indices
  have hg' : (q.m:ℝ)/10 ≤ gapFloor i j := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hg
    push_cast at hx
    apply le_trans _ (FineGate.Force.span_lower hi' hj')
    linarith only [hx]
  have h₁ : 3.5 ≤ gapFloor i j := by
    have hx : (35:ℝ) ≤ q.m := by exact_mod_cast hm
    linarith only [hx,hg']
  have h₂ : gapFloor i j ≤ 10.4 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    have hy : 0 ≤ slopeEdge j := by unfold slopeEdge Saving.Near.rate;split <;> norm_num
    have hz := mul_nonneg hy (show 0 ≤ node j+0.025 by unfold node;positivity)
    unfold gapFloor
    have hi'' : node i ≤ 10.4 := by unfold node;linarith only [hx]
    linarith only [hz,hi'']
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
  have hs := hn.saving hd₁ hd₂ h₅
  rw [hd,hf] at hs
  rw [hf] at hh₂
  have hlim := (hs _ (Early.valid hb hlo hpr false _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hr,hr'] at hlim
  have hav := uniform hp hr₀ hr₁ hb hc hlo (by omega) hpr
  rw [he] at hav hlim
  have hu := mean_order hp (pt_mono (Nat.add_le_add_right hr₂ 275))
  have hs' := sub_le_sub_left (rate_right hp R) 0
  have hd₃ : pt (width i j) ≤ pt (25*D) := pt_mono (Nat.mul_le_mul_left 25 hhi)
  have hm₁ : pt (width i j)+0.025-(Calc.rate p (pt (radius s j+275))-pt (radius s j+275)) ≤
      pt (25*D)+0.025-(pt (rightRate R)-pt (R+275)) := by
    linarith only [hd₃,hu,hs']
  have ho := mul_le_mul_of_nonneg_left hm₁
    (show 0 ≤ 0.08*((q.j:ℝ)/40) by positivity)
  have hv := mul_le_mul_of_nonneg_left
    (show floorV K ≤ floorV k from div_le_div_of_nonneg_right (Nat.cast_le.mpr hk₁) (by norm_num))
    (sub_nonneg.mpr hb₃)
  unfold Calc.rate at ho
  linarith only [hlim,hav,ho,hpay,hv,scalar ht]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Rapid.FirstGrid

end

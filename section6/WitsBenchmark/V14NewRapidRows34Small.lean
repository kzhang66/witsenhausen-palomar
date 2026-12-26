/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows34Support

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Small
open Parameters Local Local.Low TableBound Trace Packet Central Saving
open Saving.Hard.Price.Acc
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {d k j : ℕ} {x t V : ℝ}

def ledger (j : ℕ) : ℤ :=
  12500*(j:ℤ)*j - (if 75 < j then 8500*((j:ℤ)-75)^2 else 0)

private theorem small (hj : j ≤ 75) :
    (ledger j:ℝ)/10^9 = 0.125*(step j)^2 := by
  rw [ledger,if_neg (by omega),step]
  push_cast
  ring

private theorem large (hj : 75 < j) :
    (ledger j:ℝ)/10^9 = 0.04*(step j)^2+0.1275*step j-0.0478125 := by
  rw [ledger,if_pos hj,step]
  push_cast
  ring

private theorem check_angle :
    ∀ j : Fin 194, 12500*j.val*j.val*10^9 ≤
      10*7*cosLo j.val+2*87*sinLo j.val+4000000000000*j.val*j.val := by decide +kernel

theorem before (hd : 87 ≤ d) (hk : k < 28) (hj : j < 194) :
    (ledger j:ℝ)/10^9 ≤ firstGrid (((k:ℝ)+1)/100) ((d:ℝ)/40) (step j) (step (j+1)) := by
  have he : (ledger j:ℝ) ≤ ((12500*j*j:ℕ):ℝ) := by
    unfold ledger
    split
    · push_cast
      linarith only [sq_nonneg ((j:ℝ)-75)]
    push_cast
    linarith
  refine (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 10^9)).trans ?_
  apply angle_grid hj (true_angles ⟨j,hj⟩) (by omega)
  exact (check_angle ⟨j,hj⟩).trans
    (Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 (show 7 ≤ 34-k by omega)))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hd))) _)

private theorem k_threshold (hk : k < 28) : ((k:ℝ)+1)/100 ≤ 0.28 := by
  have hi : (k:ℝ) ≤ 27 := by exact_mod_cast (show k ≤ 27 by omega)
  linarith only [hi]

theorem usable (hd : 87 ≤ d) (hk : k < 28) (D : ℝ) :
    ∀ j < 800, ∃ t > 0, (ledger j:ℝ)/10^9 ≤
      entryFloor false (((k:ℝ)+1)/100) ((d:ℝ)/40) D t j := by
  intro j _
  by_cases hj : j < 194
  · refine ⟨1,one_pos,?_⟩
    simp only [entryFloor,Bool.false_eq_true,if_false,savedLower,if_pos hj]
    exact le_max_of_le_right (le_max_of_le_right (before hd hk hj))
  have hV := k_threshold hk
  obtain ⟨t,ht,he⟩ := Rows34Support.harmonics (j:=j)
    (show ((k:ℝ)+1)/100 ≤ 0.31 by linarith only [hV]) (by omega)
  refine ⟨t,ht,?_⟩
  simp only [entryFloor,Bool.false_eq_true,if_false]
  apply le_max_of_le_left
  rw [large (by omega),harmonicCell]
  have h₀ : 1.94 ≤ step j := by
    have hj' : (194:ℝ) ≤ j := by exact_mod_cast (show 194 ≤ j by omega)
    unfold step
    linarith only [hj']
  have h₁ : (87:ℝ) ≤ d := by exact_mod_cast hd
  linarith only [he,hV,h₀,mul_le_mul_of_nonneg_right h₁ (by unfold step; positivity : 0 ≤ step j)]

def top (x : ℝ) := 0.0008*x + 0.0128*x^2 + 0.0272*rightPiece 2.34375 x

theorem point_score (i j : ℕ) : (Saving.score ledger i j:ℝ)/10^9 ≤ top (Saving.knot i) := by
  have hs : step (j+1) = step j+0.01 := by unfold step;push_cast;ring
  rw [scale_score,hs,top]
  rcases le_or_gt j 75 with hj|hj
  · rw [small hj]
    linarith only [sq_nonneg (step j-0.32*Saving.knot i),
      show 0 ≤ rightPiece 2.34375 (Saving.knot i) from sq_nonneg _]
  rw [large hj]
  rcases le_total (Saving.knot i) 2.34375 with hx|hx
  · have hh : 0.75 ≤ step j := by
      have h₀ : (75:ℝ) ≤ j := by exact_mod_cast (le_of_lt hj)
      unfold step
      linarith only [h₀]
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hh),
      sq_nonneg (step j-0.75),sq_nonneg (0.75-0.32*Saving.knot i),
      show 0 ≤ rightPiece 2.34375 (Saving.knot i) from sq_nonneg _]
  rw [rightPiece,max_eq_left (sub_nonneg.mpr hx)]
  linarith only [sq_nonneg (step j + 1.59375 - Saving.knot i)]

private theorem far_identity (V d x : ℝ) :
    Saving.far V d x = V + 0.64*(x-d-4) + 0.04*rightPiece (d+8) x := by
  unfold Saving.far rightPiece
  rcases le_total (d+8) x with h|h
  · rw [max_eq_right (by linarith : d+8-x ≤ 0),max_eq_left (by linarith : 0 ≤ x-(d+8))]
    ring
  rw [max_eq_left (by linarith : 0 ≤ d+8-x),max_eq_right (by linarith : x-(d+8) ≤ 0)]
  ring

theorem far_upper (hd : 87 ≤ d) (hk : k < 28) (hx : 0 ≤ x) :
    Saving.far (((k:ℝ)+1)/100) ((d:ℝ)/40) x ≤ top x := by
  have hd' : (87:ℝ) ≤ d := by exact_mod_cast hd
  have hh : rightPiece ((d:ℝ)/40+8) x ≤ rightPiece (1.59375+8) x := by
    unfold rightPiece
    apply pow_le_pow_left₀ (le_max_right _ _)
    exact max_le_max (by linarith only [hd']) le_rfl
  refine le_trans (b:=Saving.far 0.0478125 1.59375 x) ?_ ?_
  · rw [far_identity,far_identity]
    linarith only [k_threshold hk,hd',hh]
  rcases le_total x 2.34375 with h|h
  · rw [Saving.far,max_eq_left (by linarith only [h] : 0 ≤ 1.59375+8-x)]
    exact le_trans (by linarith only [h] : _ ≤ (0:ℝ)) (by unfold top rightPiece; positivity)
  rw [Saving.far,top,rightPiece,max_eq_left (sub_nonneg.mpr h)]
  linarith only [hx,sq_nonneg (max (1.59375+8-x) 0)]

theorem knot_upper (hd : 87 ≤ d) (hk : k < 28) (i : ℕ) :
    savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) ledger i ≤ top (Saving.knot i) := by
  have hx : 0 ≤ Saving.knot i := by unfold Saving.knot; positivity
  have he : (winningScore ledger i:ℝ)/10^9 ≤ top (Saving.knot i) := by
    rw [winningScore,Int.cast_max,Int.cast_zero,←max_div_div_right (by positivity),zero_div]
    exact max_le (by unfold top rightPiece; positivity) (point_score i _)
  simp only [savedCeil,Bool.false_eq_true,false_and,if_false]
  exact max_le he (far_upper hd hk hx)

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Small
end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Small
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 28000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {n m d k : ℕ} {x lo hi u v V : ℝ}
def envelope (x : ℝ) :=
  0.0008*x+0.0128*rightPiece 0 x+(0.000025)+0.04*rightPiece 2.29 x

theorem whole (p : Parameters) (r : ℝ) :
    Integrable (fun x => envelope (x-r)) p.source :=
  (((((Rows60Second.id_int p).sub (integrable_const r)).const_mul _).add
    ((right_integrable p r 0).const_mul _)).add (integrable_const _)).add
    ((right_integrable p r 2.29).const_mul _)

theorem point (he : lo ≤ x) (hf : x ≤ hi)
    (hs : hi ≤ lo+0.05) (hl : lo < hi) (hx : 0 ≤ x)
    (hu : u ≤ top lo) (hv : v ≤ top hi) :
    Saving.chord lo hi u v x ≤ envelope x := by
  have ht : rightPiece 2.34375 hi ≤ rightPiece 2.29 x := by
    apply pow_le_pow_left₀ (le_max_right _ _) (max_le_max _ le_rfl)
    linarith only [he,hs]
  have hd := (rightUp 2.34375 hl.le).trans ht
  have hz : 0 ≤ rightPiece 2.29 x := sq_nonneg _
  let t := 0.04*rightPiece 2.29 x
  have h₁ : u ≤ 0.0008*lo+0.0128*lo^2+t := by
    unfold top at hu;unfold t;linarith only [hu,hd,hz]
  have h₂ : v ≤ 0.0008*hi+0.0128*hi^2+t := by
    unfold top at hv;unfold t;linarith only [hv,ht,hz]
  have h₃ : Saving.chord lo hi u v x ≤
      Saving.chord lo hi (0.0008*lo+0.0128*lo^2+t) (0.0008*hi+0.0128*hi^2+t) x :=
    add_le_add
     (mul_le_mul_of_nonneg_left h₁ (div_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hl.le)))
     (mul_le_mul_of_nonneg_left h₂ (div_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hl.le)))
  rw [Early.Rows60Extras.chord_quad hl] at h₃
  have h₄ : (x-lo)*(hi-x) ≤ 0.000625 := by
    linarith only [sq_nonneg (x-lo-0.025),mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hs)]
  rw [envelope,show rightPiece 0 x=x^2 by rw [rightPiece,sub_zero,max_eq_left hx]]
  unfold t at h₃
  linarith only [h₄,h₃]

theorem sum_upper (hp : p.σ=5) (hd : 87 ≤ d) (hk : k < 28)
    (r : ℝ) (n : ℕ) :
    Saving.hats p r (savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) ledger) n +
      (∫ x in Ioi (r+Saving.knot n), envelope (x-r) ∂p.source) ≤
      ∫ x in Ioi r, envelope (x-r) ∂p.source := by
  induction n with
  | zero => simp [Saving.hats,Saving.knot]
  | succ n ih =>
    have hl := Rows60Second.rise n
    obtain ⟨hc,he⟩ := Saving.hat_integral hp r
      (savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) ledger n)
      (savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) ledger (n+1)) hl.le
    have hh := whole p r
    rw [Saving.split_tail hh (show r+Saving.knot n ≤ r+Saving.knot (n+1) by linarith only [hl])] at ih
    rw [Saving.hats,Finset.sum_range_succ,add_assoc,←he]
    refine le_trans (add_le_add le_rfl (add_le_add ?_ le_rfl)) ih
    apply setIntegral_mono_on hc.integrableOn hh.integrableOn measurableSet_Ioc
    intro x hx
    have hz : 0 ≤ Saving.knot n := by unfold Saving.knot;positivity
    exact point (by linarith only [hx.1]) (by linarith only [hx.2])
      (Rows60Second.span n) hl (by linarith only [hx.1,hz])
      (knot_upper hd hk _) (knot_upper hd hk _)


theorem tail_point (hv : V ≤ 0.28) (hx : 16 ≤ x) :
    V+0.04*x^2 ≤ envelope x := by
  rw [envelope,show rightPiece 0 x=x^2 by rw [rightPiece,sub_zero,max_eq_left (by linarith only [hx])],
    rightPiece,max_eq_left (by linarith only [hx] : 0 ≤ x-2.29)]
  linarith only [hv,hx,sq_nonneg (x-16)]

theorem mean (hp : p.σ=5) (r : ℝ) :
    (∫ x in Ioi r, envelope (x-r) ∂p.source)/tail p r =
      0.0008*(Calc.rate p r-r)+0.0128*rightEffort p r 0+(0.000025)+
        0.04*rightEffort p r 2.29 := by
  have he := trial_right hp r (le_refl (0:ℝ))
  have ht := trial_right hp r (by norm_num : (0:ℝ) ≤ 2.29)
  rw [conditional_formula] at ht he
  change (∫ x in Ioi r, rightPiece 0 (x-r) ∂p.source)/tail p r = rightEffort p r 0 at he
  change (∫ x in Ioi r, rightPiece 2.29 (x-r) ∂p.source)/tail p r = rightEffort p r 2.29 at ht
  have ha : Integrable (fun x => 0.0008*(x-r)) p.source :=
    ((Rows60Second.id_int p).sub (integrable_const r)).const_mul _
  have hb := (right_integrable p r 0).const_mul (0.0128:ℝ)
  have hc := integrable_const (μ:=p.source) (0.000025:ℝ)
  have hd := (right_integrable p r 2.29).const_mul (0.04:ℝ)
  have hab : Integrable (fun x => 0.0008*(x-r)+0.0128*rightPiece 0 (x-r)) p.source :=
    ha.add hb
  have habc : Integrable (fun x => 0.0008*(x-r)+0.0128*rightPiece 0 (x-r)+(0.000025)) p.source :=
    hab.add hc
  unfold envelope
  rw [integral_add habc.integrableOn hd.integrableOn,
    integral_add hab.integrableOn hc.integrableOn,
    integral_add ha.integrableOn hb.integrableOn,integral_const_mul,integral_const_mul,
    integral_const_mul,setIntegral_const,smul_eq_mul,add_div,add_div,add_div,
    mul_div_assoc (0.0008:ℝ),mul_div_assoc (0.0128:ℝ),mul_div_assoc (0.04:ℝ),he,ht,
    Rows60Second.moment hp,Rows60Second.late,div_self (tpos p r).ne',mul_one]
  change 0.0008*(Calc.rate p r-r)+0.0128*rightEffort p r 0+tail p r*(0.000025)/tail p r+
        0.04*rightEffort p r 2.29 = _
  rw [mul_div_cancel_left₀ _ (tpos p r).ne']

theorem average (hp : p.σ=5) (hd : 87 ≤ d) (hk : k < 28) (r : ℝ) :
    Saving.Aupper p r (((k:ℝ)+1)/100) (savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) ledger) ≤
      0.0008*(Calc.rate p r-r)+0.0128*rightEffort p r 0+(0.000025)+
        0.04*rightEffort p r 2.29 := by
  have hh := sum_upper hp hd hk r 320
  rw [show Saving.knot 320 = 16 by norm_num [Saving.knot]] at hh
  have hv : ((k:ℝ)+1)/100 ≤ 0.28 := by
    have ht : (k:ℝ) ≤ 27 := by exact_mod_cast (show k ≤ 27 by omega)
    linarith only [ht]
  obtain ⟨hi,he⟩ := after_integral hp r (((k:ℝ)+1)/100)
  have hz : after p r (((k:ℝ)+1)/100) ≤ ∫ x in Ioi (r+16), envelope (x-r) ∂p.source := by
    rw [←he]
    apply setIntegral_mono_on hi.integrableOn (whole p r).integrableOn measurableSet_Ioi
    intro x hx
    exact tail_point hv (by linarith only [mem_Ioi.mp hx])
  unfold Saving.Aupper
  exact (div_le_div_of_nonneg_right ((add_le_add le_rfl hz).trans hh) (tpos p r).le).trans
    (mean hp r).le

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Small
end
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Small
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price Calc.Rows60RayCap
open Calc (pt)
open Rows60Rapid (radius width leftRate rightRate rate_left rate_right mean_order price_order)
set_option maxHeartbeats 25000000
set_option maxRecDepth 45000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k K r R d D u h C E : ℕ}
variable {m L β ξ c y w : ℝ}

def firstCost (r : ℕ) := thousand (Calc.charge r r)+1
def lastCost (r : ℕ) := thousand (Calc.charge r (r+2290))+1

def Strict (q : Quote) (k r d u h C E : ℕ) : Prop :=
  1000000*k*q.l + 100000000*q.p +
    Saving.Hard.Price.scale*(200*q.j*(d+r+300)+2500*q.j^2+80*u+
      1280*E+2500+4000*C) <
  1000000*k*Saving.Hard.Price.scale + Saving.Hard.Price.scale*(200*q.j*h)

def Region (q : Quote) (K r R D : ℕ) : Prop :=
  35 ≤ q.m ∧ 0 < r ∧
  Strict q K R (25*D) (leftRate r) (rightRate R) (lastCost r) (firstCost r)

instance (q : Quote) (K r R D : ℕ) : Decidable (Region q K r R D) := by
  unfold Region Strict
  infer_instance

private theorem pt_mono {a b : ℕ} (h : a ≤ b) : pt a ≤ pt b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem first_cost (hp : p.σ=5) (hr : 0 < r) :
    rightEffort p (pt r) 0 ≤ pt (firstCost r) :=
  (Calc.charge_upper hp hr le_rfl (add_zero (pt r))).trans (round_up _).le

theorem scalar (hm : Strict q k r d u h C E) :
    0 < (1-asDyadic q.l)*floorV k-asDyadic q.p-
      0.08*((q.j:ℝ)/40)*(pt d+0.025-(pt h-pt (r+275)))-
      0.04*((q.j:ℝ)/40)^2-
      (0.0008*pt u+0.0128*pt E+0.000025+0.04*pt C) := by
  have hn := Nat.cast_lt (α:=ℝ) |>.mpr hm
  unfold asDyadic floorV pt
  norm_num [Saving.Hard.Price.scale] at hn
  push_cast
  linarith only [hn]

theorem last_cost (hp : p.σ=5) (hr : 0 < r) :
    rightEffort p (pt r) 2.29 ≤ pt (lastCost r) :=
  (Calc.charge_upper hp hr (Nat.le_add_right r 2290)
    (show pt r+2.29=pt (r+2290) by unfold pt;push_cast;ring)).trans (round_up _).le

theorem uniform (hp : p.σ=5) (hr : 0 < r) (hR : r ≤ R)
    (hd : 87 ≤ d) (hk : k < 28) :
    Saving.Aupper p (pt R) (((k:ℝ)+1)/100) (savedCeil false (((k:ℝ)+1)/100)
      ((d:ℝ)/40) ledger) ≤
      0.0008*pt (leftRate r)+0.0128*pt (firstCost r)+0.000025+
        0.04*pt (lastCost r) := by
  have hy := (mean_order hp (pt_mono hR)).trans (rate_left hp hr)
  have he := (price_order hp (pt_mono hR) le_rfl le_rfl).trans (first_cost hp hr)
  have hx := (price_order hp (pt_mono hR) (by norm_num : (0:ℝ) ≤ 2.29) le_rfl).trans
    (last_cost hp hr)
  exact (average hp hd hk (pt R)).trans
    (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hy (by norm_num))
      (mul_le_mul_of_nonneg_left he (by norm_num)))
      le_rfl) (mul_le_mul_of_nonneg_left hx (by norm_num)))

theorem reject (hp : p.σ=5) (hq : Good q) (h : Region q K r R D)
    (hg : 20*q.m ≤ FineGate.Force.spanGap i j) (hij : j+2 ≤ i) (hi : i ≤ 416)
    (hr₁ : r ≤ radius s j) (hr₂ : radius s j ≤ R)
    (hlo : 87 ≤ i-j) (hhi : i-j ≤ D)
    (hk₁ : K ≤ k) (hk : k ≤ q.k) (hpr : k < 28) :
    ¬Necessary p false s i j k m L β ξ c y w := by
  intro hn
  obtain ⟨hm,hr₀,ht⟩ := h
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
  have hlim := (hs _ (usable hlo hpr _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hr,hr'] at hlim
  have hav := uniform hp hr₀ hr₁ hlo hpr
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

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Small

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40Credit

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Early.Rows40Advanced
open Parameters Local Local.Low TableBound Trace Packet Central Saving Hard.Price.Acc
set_option maxHeartbeats 22000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {d k j K : ℕ} {b : Band}

/-- A bound allowing negative first-grid cosine coefficients. -/
def raisedShort (b : Band) (j : ℕ) : Prop :=
  (b.K ≤ 35 ∧ shortOK b j) ∨ tax b j = 0 ∨
    (tax b j+1308*(b.K-35)*(j+1)^2)*10^9 ≤ 2*b.L*sinLo j+4000000000000*j*j

def extended (b : Band) (j : ℕ) : Prop :=
  tax b j + 10000000*b.K + 101 + 320000*j ≤ 4000*j*(5*b.L+j)+166400000

def Raised (b : Band) : Prop :=
  b.K ≤ 48 ∧ 16000000 ≤ b.P*b.Q ∧ b.Q ≤ 4000 ∧
  (∀ j : Fin 194, raisedShort b j) ∧ (∀ j : Fin 607, extended b (194+j.val))

instance (b : Band) : Decidable (Raised b) := by
  unfold Raised raisedShort extended shortOK
  infer_instance

theorem raised_cos (hk : k < K) (j : ℕ) :
    (-((K-35 : ℕ):ℝ)/100) * (1.308*(step (j+1))^2) ≤
      (0.35-((k:ℝ)+1)/100) * (1-Real.cos (freq*
        (if ((k:ℝ)+1)/100 ≤ 0.35 then step j else step (j+1)))) := by
  let t := if ((k:ℝ)+1)/100 ≤ 0.35 then step j else step (j+1)
  have hw : 0 ≤ t ∧ t ≤ step (j+1) := by
    unfold t
    split
    · unfold step
      push_cast
      constructor
      · positivity
      linarith
    exact ⟨by unfold step; positivity,le_rfl⟩
  have he := pow_le_pow_left₀ hw.1 hw.2 2
  have hx : 1-Real.cos (freq*t) ≤ 1.308*(step (j+1))^2 := by
    have hy := Real.one_sub_sq_div_two_le_cos (x:=freq*t)
    rw [mul_pow,freq_sq] at hy
    linarith only [hy,he,sq_nonneg (step (j+1))]
  have hz : (k:ℝ)+1 ≤ 35+((K-35 : ℕ):ℝ) := by
    exact_mod_cast (show k+1 ≤ 35+(K-35) by omega)
  have hr : -((K-35 : ℕ):ℝ)/100 ≤ 0.35-((k:ℝ)+1)/100 := by linarith only [hz]
  exact (mul_le_mul_of_nonpos_left hx
    (show -((K-35 : ℕ):ℝ)/100 ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))).trans
    (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (Real.cos_le_one _)))

theorem raised_short (hb : Raised b) (hd : b.L ≤ d) (hk : k < b.K) (hj : j < 194) :
    (costs b j:ℝ)/10^9 ≤ max 0
      (firstGrid (((k:ℝ)+1)/100) ((d:ℝ)/40) (step j) (step (j+1))) := by
  have ht : raisedShort b j := hb.2.2.2.1 ⟨j,hj⟩
  unfold costs
  rw [Int.cast_natCast]
  rcases ht with ⟨he,ht⟩|ht|ht
  · apply le_max_of_le_right
    apply angle_grid hj (true_angles ⟨j,hj⟩) (by omega)
    apply ht.trans
    have hz : 35-b.K ≤ 34-k := by omega
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hz))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd))) _
  · rw [ht,Nat.cast_zero,zero_div]
    exact le_max_left _ _
  apply le_max_of_le_right
  have hy := ht.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right (sinLo j) (Nat.mul_le_mul_left 2 hd)) _)
  have hu := Nat.cast_le (α:=ℝ) |>.mpr hy
  push_cast at hu
  obtain ⟨_,hs⟩ := local_wave hj (true_angles ⟨j,hj⟩)
  have hs' := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) d)
  have hc := raised_cos hk j
  unfold firstGrid
  unfold step at *
  push_cast at hc ⊢
  linarith only [hu,hc,hs']

theorem raised_long (hb : Raised b) (hd : b.L ≤ d) (hk : k < b.K) (hj : 194 ≤ j) (hu : j ≤ 800) :
    (costs b j:ℝ)/10^9+((k:ℝ)+1)/100+0.000000101+0.032*step j ≤
      price ((d:ℝ)/40) (step j)+0.1664 := by
  have ht : extended b (194+(j-194)) := hb.2.2.2.2 ⟨j-194,by omega⟩
  rw [Nat.add_sub_of_le hj] at ht
  have he : tax b j + 10000000*(k+1)+101+320000*j ≤ 4000*j*(5*d+j)+166400000 :=
    le_trans (by gcongr;omega) (ht.trans (by gcongr))
  have hf := Nat.cast_le (α:=ℝ) |>.mpr he
  unfold costs price step
  push_cast at hf ⊢
  linarith only [hf]

theorem raised_valid (hb : Raised b) (hd : b.L ≤ d) (hk : k < b.K) (next : Bool) (D : ℝ) :
    ∀ j < 800, ∃ t > 0, (costs b j:ℝ)/10^9 ≤
      entryFloor next (((k:ℝ)+1)/100) ((d:ℝ)/40) D t j := by
  intro j hj
  have h (t : ℝ) : savedLower (((k:ℝ)+1)/100) ((d:ℝ)/40) t j ≤
      entryFloor next (((k:ℝ)+1)/100) ((d:ℝ)/40) D t j := by
    unfold entryFloor
    split
    · exact le_max_left _ _
    exact le_rfl
  by_cases hs : j < 194
  · refine ⟨1,one_pos,le_trans ?_ (h _)⟩
    apply le_max_of_le_right
    rw [if_pos hs]
    exact raised_short hb hd hk hs
  have hx : (k:ℝ) ≤ 47 := by exact_mod_cast (show k ≤ 47 from by have := hb.1;omega)
  obtain ⟨t,ht,he⟩ := Rows40Harm.harmonics
    (show ((k:ℝ)+1)/100 ≤ 0.48 by linarith only [hx])
    (show Rows40Harm.Safe (((k:ℝ)+1)/100) j from Or.inl (by omega))
  refine ⟨t,ht,le_trans ?_ (h _)⟩
  apply le_max_of_le_left
  have hp := raised_long hb hd hk (by omega : 194 ≤ j) hj.le
  unfold price at hp
  unfold harmonicCell
  linarith only [hp,he]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Early.Rows40Advanced

end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Early.Rows40Advanced
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 40000000
set_option maxRecDepth 48000
set_option Elab.async false

variable {d k j i : ℕ} {b : Band} {x V u v lo hi : ℝ} {p : Parameters}
theorem raised_product (hb : Raised b) (x y : ℝ) :
    0.08*x*y ≤ quad b*x^2 + coef b*y^2 := by
  have hp := Nat.cast_le (α:=ℝ) |>.mpr hb.2.1
  push_cast at hp
  have hq : 0 < b.Q := by
    by_contra! hx
    have he := hb.2.1
    rw [show b.Q=0 by omega,mul_zero] at he
    omega
  have hqp : 0 < quad b := by unfold quad;positivity
  have hcp : 0.0016 ≤ coef b * quad b := by
    unfold coef quad
    linarith only [hp]
  apply le_of_mul_le_mul_right _ hqp
  linarith only [mul_le_mul_of_nonneg_right hcp (sq_nonneg y),sq_nonneg (quad b*x-0.04*y)]

theorem raised_score_bound (hb : Raised b) (i j : ℕ) :
    (Saving.score (costs b) i j : ℝ)/10^9 ≤ top b (Saving.knot i) := by
  have he : step (j+1) = step j+0.01 := by unfold step;push_cast;ring
  rw [scale_score,he,top]
  linarith only [tax_bound b j, raised_product hb (Saving.knot i) (step j),
    show 0 ≤ rightPiece 8.05 (Saving.knot i) from sq_nonneg _]

theorem raised_far_bound (hb : Raised b) (hd : b.L ≤ d) (hd' : 2 ≤ d) (hk : k < b.K) (hx : 0 ≤ x) :
    Saving.far (((k:ℝ)+1)/100) ((d:ℝ)/40) x ≤ top b x := by
  have hl := raised_long hb hd hk (by decide : 194 ≤ 800) le_rfl
  have ht := tax_bound b 800
  have hp := raised_product hb x (step 800)
  rw [show step 800 = 8 by norm_num [step]] at hl ht hp
  have hq : 8.05 ≤ (d:ℝ)/40+8 := by
    have hh : (2:ℝ) ≤ d := by exact_mod_cast hd'
    linarith only [hh]
  have hh : rightPiece ((d:ℝ)/40+8) x ≤ rightPiece 8.05 x := by
    unfold rightPiece
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_left hq _) le_rfl) 2
  unfold price at hl
  unfold Saving.far top
  rcases le_total x ((d:ℝ)/40+8) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [hl,ht,hp,hx,show 0 ≤ rightPiece 8.05 x from sq_nonneg _]
  rw [max_eq_right (sub_nonpos.mpr h)]
  rw [rightPiece,max_eq_left (sub_nonneg.mpr h)] at hh
  linarith only [hl,ht,hp,hx,hh]

theorem raised_knot_bound (hb : Raised b) (hd : b.L ≤ d) (hd' : 2 ≤ d) (hk : k < b.K)
    (next : Bool) (i : ℕ) :
    savedCeil next (((k:ℝ)+1)/100) ((d:ℝ)/40) (costs b) i ≤ top b (Saving.knot i) := by
  have hx : 0 ≤ Saving.knot i := by unfold Saving.knot;positivity
  have hh : (winningScore (costs b) i:ℝ)/10^9 ≤ top b (Saving.knot i) := by
    rw [winningScore,Int.cast_max,Int.cast_zero,←max_div_div_right (by positivity),zero_div]
    exact max_le (by unfold top quad slack rightPiece;positivity) (raised_score_bound hb i _)
  have he := max_le hh (raised_far_bound hb hd hd' hk hx)
  unfold savedCeil
  dsimp only
  split
  · exact (min_le_left _ _).trans he
  exact he

theorem raised_point (hb : Raised b) (he : lo ≤ x) (hf : x ≤ hi)
    (hs : hi ≤ lo+0.05) (hl : lo < hi) (hx : 0 ≤ x)
    (hu : u ≤ top b lo) (hv : v ≤ top b hi) :
    Saving.chord lo hi u v x ≤ Rows60Extras.envelope b x := by
  have ht : rightPiece 8.05 hi ≤ rightPiece 8 x := by
    apply pow_le_pow_left₀ (le_max_right _ _) (max_le_max _ le_rfl)
    linarith only [he,hs]
  have hd := (rightUp 8.05 hl.le).trans ht
  have hz : 0 ≤ rightPiece 8 x := sq_nonneg _
  let t := slack b+0.10*rightPiece 8 x
  have h₁ : u ≤ 0.0008*lo+quad b*lo^2+t := by
    unfold top at hu;unfold t;linarith only [hu,hd,hz]
  have h₂ : v ≤ 0.0008*hi+quad b*hi^2+t := by
    unfold top at hv;unfold t;linarith only [hv,ht,hz]
  have h₃ : Saving.chord lo hi u v x ≤
      Saving.chord lo hi (0.0008*lo+quad b*lo^2+t) (0.0008*hi+quad b*hi^2+t) x :=
    add_le_add
     (mul_le_mul_of_nonneg_left h₁ (div_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hl.le)))
     (mul_le_mul_of_nonneg_left h₂ (div_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hl.le)))
  rw [Rows60Extras.chord_quad hl] at h₃
  have h₄ : (x-lo)*(hi-x) ≤ 0.000625 := by
    linarith only [sq_nonneg (x-lo-0.025),mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hs)]
  have hq : quad b ≤ 0.04 := by
    have hw := Nat.cast_le (α:=ℝ) |>.mpr hb.2.2.1
    push_cast at hw
    unfold quad
    linarith only [hw]
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ quad b by unfold quad;positivity)
  rw [Rows60Extras.envelope,show rightPiece 0 x=x^2 by rw [rightPiece,sub_zero,max_eq_left hx]]
  unfold t at h₃
  linarith only [h₅,hq,h₃]

theorem raised_sum_upper (hp : p.σ=5) (hb : Raised b) (hd : b.L ≤ d) (hd' : 2 ≤ d) (hk : k < b.K)
    (next : Bool) (r : ℝ) (n : ℕ) :
    Saving.hats p r (savedCeil next (((k:ℝ)+1)/100) ((d:ℝ)/40) (costs b)) n +
      (∫ x in Ioi (r+Saving.knot n), Rows60Extras.envelope b (x-r) ∂p.source) ≤
      ∫ x in Ioi r, Rows60Extras.envelope b (x-r) ∂p.source := by
  induction n with
  | zero => simp [Saving.hats,Saving.knot]
  | succ n ih =>
    have hl := Rows60Second.rise n
    obtain ⟨hc,he⟩ := Saving.hat_integral hp r
      (savedCeil next (((k:ℝ)+1)/100) ((d:ℝ)/40) (costs b) n)
      (savedCeil next (((k:ℝ)+1)/100) ((d:ℝ)/40) (costs b) (n+1)) hl.le
    have hh := Rows60Extras.whole p b r
    rw [Saving.split_tail hh (show r+Saving.knot n ≤ r+Saving.knot (n+1) by linarith only [hl])] at ih
    rw [Saving.hats,Finset.sum_range_succ,add_assoc,←he]
    refine le_trans (add_le_add le_rfl (add_le_add ?_ le_rfl)) ih
    apply setIntegral_mono_on hc.integrableOn hh.integrableOn measurableSet_Ioc
    intro x hx
    have hz : 0 ≤ Saving.knot n := by unfold Saving.knot;positivity
    exact raised_point hb (by linarith only [hx.1]) (by linarith only [hx.2])
      (Rows60Second.span n) hl (by linarith only [hx.1,hz])
      (raised_knot_bound hb hd hd' hk next _) (raised_knot_bound hb hd hd' hk next _)

theorem raised_tail_point (hq : 2000 ≤ b.Q) (hv : V ≤ 0.50) (hx : 16 ≤ x) :
    V+0.04*x^2 ≤ Rows60Extras.envelope b x := by
  have hl : 0.02 ≤ quad b := by
    have hp := Nat.cast_le (α:=ℝ) |>.mpr hq
    push_cast at hp
    unfold quad
    linarith only [hp]
  have hw := pow_le_pow_left₀ (by norm_num) hx 2
  have hh : x/2 ≤ max (x-8) 0 := le_max_of_le_left (by linarith only [hx])
  have hp := pow_le_pow_left₀ (by linarith only [hx]) hh 2
  rw [Rows60Extras.envelope,show rightPiece 0 x=x^2 by rw [rightPiece,sub_zero,max_eq_left (by linarith only [hx])]]
  unfold rightPiece
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg x),hp,hw,hv,hx,
    show 0 ≤ slack b by unfold slack;positivity]

theorem raised_average (hp : p.σ=5) (hb : Raised b) (hq : 2000 ≤ b.Q) (hd : b.L ≤ d)
    (hd' : 2 ≤ d) (hk : k < b.K) (next : Bool) (r : ℝ) :
    Saving.Aupper p r (((k:ℝ)+1)/100) (savedCeil next (((k:ℝ)+1)/100) ((d:ℝ)/40) (costs b)) ≤
      0.0008*(Calc.rate p r-r)+quad b*rightEffort p r 0+(slack b+0.000025)+
        0.10*rightEffort p r 8 := by
  have hh := raised_sum_upper hp hb hd hd' hk next r 320
  rw [show Saving.knot 320 = 16 by norm_num [Saving.knot]] at hh
  have hv : ((k:ℝ)+1)/100 ≤ 0.50 := by
    have ht : (k:ℝ) ≤ 49 := by exact_mod_cast (show k ≤ 49 from by have := hb.1;omega)
    linarith only [ht]
  obtain ⟨hi,he⟩ := after_integral hp r (((k:ℝ)+1)/100)
  have hz : after p r (((k:ℝ)+1)/100) ≤ ∫ x in Ioi (r+16), Rows60Extras.envelope b (x-r) ∂p.source := by
    rw [←he]
    apply setIntegral_mono_on hi.integrableOn (Rows60Extras.whole p b r).integrableOn measurableSet_Ioi
    intro x hx
    exact raised_tail_point hq hv (by linarith only [mem_Ioi.mp hx])
  unfold Saving.Aupper
  exact (div_le_div_of_nonneg_right ((add_le_add le_rfl hz).trans hh) (tpos p r).le).trans
    (Rows60Extras.mean hp b r).le

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Early.Rows40Advanced

namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Rapid.FirstGrid.Rows40Advanced
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
open Calc.Rows60RayCap (thousand round_up)
set_option maxHeartbeats 24000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k K r R d D u h C E : ℕ} {b : Early.Band}
variable {m L β ξ c y w : ℝ}

private theorem pt_mono {a b : ℕ} (h : a ≤ b) : pt a ≤ pt b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem raised_uniform (hp : p.σ=5) (hr : 0 < r) (hR : r ≤ R)
    (hb : Early.Rows40Advanced.Raised b) (hq : 2000 ≤ b.Q) (hd : b.L ≤ d) (hd' : 2 ≤ d) (hk : k < b.K) :
    Saving.Aupper p (pt R) (((k:ℝ)+1)/100) (savedCeil false (((k:ℝ)+1)/100)
      ((d:ℝ)/40) (Early.costs b)) ≤
      0.0008*pt (leftRate r)+Early.quad b*pt (firstCost r)+(Early.slack b+0.000025)+
        0.10*pt (lastCost r) := by
  have hy := (mean_order hp (pt_mono hR)).trans (rate_left hp hr)
  have he := (price_order hp (pt_mono hR) le_rfl le_rfl).trans (first_cost hp hr)
  have hx := (price_order hp (pt_mono hR) (by norm_num : (0:ℝ) ≤ 8) le_rfl).trans
    (last_cost hp hr)
  exact (Early.Rows40Advanced.raised_average hp hb hq hd hd' hk false (pt R)).trans
    (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hy (by norm_num))
      (mul_le_mul_of_nonneg_left he (by unfold Early.quad;positivity)))
      le_rfl) (mul_le_mul_of_nonneg_left hx (by norm_num)))

theorem reject_raised (hp : p.σ=5) (hb : Early.Rows40Advanced.Raised b) (hq : Good q) (h : Region b q K r R D)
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
  have hlim := (hs _ (Early.Rows40Advanced.raised_valid hb hlo hpr false _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hr,hr'] at hlim
  have hav := raised_uniform hp hr₀ hr₁ hb hc hlo (by omega) hpr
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

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Rapid.FirstGrid.Rows40Advanced

end

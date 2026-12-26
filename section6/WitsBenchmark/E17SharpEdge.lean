/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17SharpMoment_M

@[expose] public section

/-! E.17, sharp half-line risk: explicit upper and lower edges for the posterior mean of two narrow
packets at a true gap in a cell and at a one-sided mass ratio. The first-order term `p*y` (share
times gap) is exact; the corrections are proportional to the bound `v` of the two variances. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option autoImplicit false
variable {U V : Measure ℝ} {A : Span}
  {v y z r t s l h f e p m n o x F G D E H a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : ℝ}

def lone (x : ℝ) := x/(1+x)

theorem lone_range (hx : 0 ≤ x) : 0 ≤ lone x ∧ lone x < 1 := by
  unfold lone
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith only)⟩

theorem lone_mono (hx : 0 ≤ x) (hy : x ≤ y) : lone x ≤ lone y := by
  have hp := hx.trans hy
  unfold lone
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hy]

/-- Exact deviation of the pair mean from `p*y`. -/
theorem pair_identity (ho : 0 ≤ o) (h : H*(F+o*G)=D+o*(y*G+E)) :
    (H-lone o*y)*((1-lone o)*F+lone o*G) =
      (1-lone o)*(D-lone o*y*(F-1))+lone o*(E+(1-lone o)*y*(G-1)) := by
  obtain ⟨q,hq⟩ : ∃ q, q = (1+o)⁻¹ := ⟨_,rfl⟩
  have hp : lone o = o*q := by rw [hq];rfl
  have hq' : q*(1+o)=1 := by rw [hq];exact inv_mul_cancel₀ (by positivity)
  have h1 : 1-lone o = q := by rw [hp];linarith only [hq']
  rw [h1,hp]
  linear_combination q*h-o*q*y*G*hq'

theorem prod_below (hs : s ≤ x) (ht : x ≤ t) (c : ℝ) : min (s*c) (t*c) ≤ x*c := by
  rcases le_total 0 c with h|h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hs h)
  exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right ht h)

theorem prod_above (hs : s ≤ x) (ht : x ≤ t) (c : ℝ) : x*c ≤ max (s*c) (t*c) := by
  rcases le_total 0 c with h|h
  · exact (mul_le_mul_of_nonneg_right ht h).trans (le_max_right _ _)
  exact (mul_le_mul_of_nonpos_right hs h).trans (le_max_left _ _)

/-- Real-number form of the upper edge. -/
theorem high_real (hv : 0 ≤ v) (hv' : v < 2) (ho : 0 ≤ o) (h' : H*(F+o*G)=D+o*(y*G+E))
    (hF : 1-v/2 ≤ F) (hG : 1-v/2 ≤ G) (hm : 0 ≤ m) (hm' : m ≤ v) (hn : 0 ≤ n) (hn' : n ≤ v)
    (hD : D ≤ a₁*m) (hF' : 1+b₀*m ≤ F) (hE : E ≤ c₁*n) (hG' : G ≤ 1+d₁*n)
    (hf : 0 ≤ f) (hp : f ≤ lone o) (he : lone o ≤ e) (hl : 0 ≤ l) (hy : l ≤ y) (hh : y ≤ h) :
    H ≤ h*e+v/(1-v/2)*(max (a₁-min (l*f*b₀) (h*e*b₀)) 0*(1-f)+max (c₁+h*(1-f)*max d₁ 0) 0*e) := by
  obtain ⟨p₀,p₁⟩ := lone_range ho
  have hw : 0 < 1-v/2 := by linarith only [hv']
  have hi := pair_identity ho h'
  set p := lone o with hpp
  have hq : 0 ≤ 1-p := by linarith only [p₁]
  have y₀ := hl.trans hy
  have h₀ := y₀.trans hh
  set X := max (a₁-min (l*f*b₀) (h*e*b₀)) 0 with hX
  set Y := max (c₁+h*(1-f)*max d₁ 0) 0 with hY
  have X₀ : 0 ≤ X := le_max_right _ _
  have Y₀ : 0 ≤ Y := le_max_right _ _
  have s₁ : l*f ≤ p*y := by rw [mul_comm p];exact mul_le_mul hy hp hf y₀
  have s₂ : p*y ≤ h*e := by rw [mul_comm p];exact mul_le_mul hh he p₀ h₀
  have n₁ : D-p*y*(F-1) ≤ v*X := by
    have k₁ : p*y*(b₀*m) ≤ p*y*(F-1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hF']) (mul_nonneg p₀ y₀)
    have k₂ : a₁-p*y*b₀ ≤ X := le_trans (by linarith only [prod_below s₁ s₂ b₀]) (le_max_left _ _)
    have k₃ := mul_le_mul_of_nonneg_right k₂ hm
    have k₄ := mul_le_mul_of_nonneg_right hm' X₀
    linarith only [hD,k₁,k₃,k₄]
  have n₂ : E+(1-p)*y*(G-1) ≤ v*Y := by
    have k₁ : (1-p)*y*(G-1) ≤ (1-p)*y*(d₁*n) :=
      mul_le_mul_of_nonneg_left (by linarith only [hG']) (mul_nonneg hq y₀)
    have k₂ : (1-p)*y*d₁ ≤ h*(1-f)*max d₁ 0 := by
      refine (mul_le_mul_of_nonneg_left (le_max_left d₁ 0) (mul_nonneg hq y₀)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
      rw [mul_comm (1-p)]
      exact mul_le_mul hh (by linarith only [hp]) hq h₀
    have k₃ : c₁+(1-p)*y*d₁ ≤ Y := le_trans (by linarith only [k₂]) (le_max_left _ _)
    have k₄ := mul_le_mul_of_nonneg_right k₃ hn
    have k₅ := mul_le_mul_of_nonneg_right hn' Y₀
    linarith only [hE,k₁,k₄,k₅]
  have n₃ : (H-p*y)*((1-p)*F+p*G) ≤ v*(X*(1-f)+Y*e) := by
    rw [hi]
    have k₁ := mul_le_mul_of_nonneg_left n₁ hq
    have k₂ := mul_le_mul_of_nonneg_left n₂ p₀
    have k₃ := mul_le_mul_of_nonneg_left (show 1-p ≤ 1-f by linarith only [hp]) (mul_nonneg hv X₀)
    have k₄ := mul_le_mul_of_nonneg_left he (mul_nonneg hv Y₀)
    linarith only [k₁,k₂,k₃,k₄]
  have hW : 1-v/2 ≤ (1-p)*F+p*G := by
    linarith only [mul_le_mul_of_nonneg_left hF hq,mul_le_mul_of_nonneg_left hG p₀]
  have hS : 0 ≤ v*(X*(1-f)+Y*e) := mul_nonneg hv (add_nonneg
    (mul_nonneg X₀ (by linarith only [hp,p₁])) (mul_nonneg Y₀ (p₀.trans he)))
  have n₄ : H-p*y ≤ v*(X*(1-f)+Y*e)/(1-v/2) := by
    rw [le_div_iff₀ hw]
    rcases le_total (H-p*y) 0 with k|k
    · exact (mul_nonpos_of_nonpos_of_nonneg k hw.le).trans hS
    exact (mul_le_mul_of_nonneg_left hW k).trans n₃
  have n₅ : v/(1-v/2)*(X*(1-f)+Y*e) = v*(X*(1-f)+Y*e)/(1-v/2) := by ring
  rw [n₅]
  linarith only [n₄,s₂]

/-- Real-number form of the lower edge. -/
theorem low_real (hv : 0 ≤ v) (hv' : v < 2) (ho : 0 ≤ o) (h' : H*(F+o*G)=D+o*(y*G+E))
    (hF : 1-v/2 ≤ F) (hG : 1-v/2 ≤ G) (hm : 0 ≤ m) (hm' : m ≤ v) (hn : 0 ≤ n) (hn' : n ≤ v)
    (hD : a₀*m ≤ D) (hF' : F ≤ 1+b₁*m) (hE : c₀*n ≤ E) (hG' : 1+d₀*n ≤ G)
    (hf : 0 ≤ f) (hp : f ≤ lone o) (he : lone o ≤ e) (he' : e ≤ 1)
    (hl : 0 ≤ l) (hy : l ≤ y) (hh : y ≤ h) :
    l*f+v/(1-v/2)*(min (a₀-max (l*f*b₁) (h*e*b₁)) 0*(1-f)+
      min (c₀+min (l*(1-e)*d₀) (h*(1-f)*d₀)) 0*e) ≤ H := by
  obtain ⟨p₀,p₁⟩ := lone_range ho
  have hw : 0 < 1-v/2 := by linarith only [hv']
  have hi := pair_identity ho h'
  set p := lone o with hpp
  have hq : 0 ≤ 1-p := by linarith only [p₁]
  have y₀ := hl.trans hy
  have h₀ := y₀.trans hh
  set X := min (a₀-max (l*f*b₁) (h*e*b₁)) 0 with hX
  set Y := min (c₀+min (l*(1-e)*d₀) (h*(1-f)*d₀)) 0 with hY
  have X₀ : X ≤ 0 := min_le_right _ _
  have Y₀ : Y ≤ 0 := min_le_right _ _
  have s₁ : l*f ≤ p*y := by rw [mul_comm p];exact mul_le_mul hy hp hf y₀
  have s₂ : p*y ≤ h*e := by rw [mul_comm p];exact mul_le_mul hh he p₀ h₀
  have s₃ : l*(1-e) ≤ (1-p)*y := by
    rw [mul_comm (1-p)];exact mul_le_mul hy (by linarith only [he]) (by linarith only [he']) y₀
  have s₄ : (1-p)*y ≤ h*(1-f) := by
    rw [mul_comm (1-p)];exact mul_le_mul hh (by linarith only [hp]) hq h₀
  have n₁ : v*X ≤ D-p*y*(F-1) := by
    have k₁ : p*y*(F-1) ≤ p*y*(b₁*m) :=
      mul_le_mul_of_nonneg_left (by linarith only [hF']) (mul_nonneg p₀ y₀)
    have k₂ : X ≤ a₀-p*y*b₁ := (min_le_left _ _).trans (by linarith only [prod_above s₁ s₂ b₁])
    have k₃ := mul_le_mul_of_nonneg_right k₂ hm
    have k₄ := mul_le_mul_of_nonpos_right hm' X₀
    linarith only [hD,k₁,k₃,k₄]
  have n₂ : v*Y ≤ E+(1-p)*y*(G-1) := by
    have k₁ : (1-p)*y*(d₀*n) ≤ (1-p)*y*(G-1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hG']) (mul_nonneg hq y₀)
    have k₃ : Y ≤ c₀+(1-p)*y*d₀ := (min_le_left _ _).trans (by linarith only [prod_below s₃ s₄ d₀])
    have k₄ := mul_le_mul_of_nonneg_right k₃ hn
    have k₅ := mul_le_mul_of_nonpos_right hn' Y₀
    linarith only [hE,k₁,k₄,k₅]
  have n₃ : v*(X*(1-f)+Y*e) ≤ (H-p*y)*((1-p)*F+p*G) := by
    rw [hi]
    have k₁ := mul_le_mul_of_nonneg_left n₁ hq
    have k₂ := mul_le_mul_of_nonneg_left n₂ p₀
    have k₃ := mul_le_mul_of_nonpos_left (show 1-p ≤ 1-f by linarith only [hp])
      (mul_nonpos_of_nonneg_of_nonpos hv X₀)
    have k₄ := mul_le_mul_of_nonpos_left he (mul_nonpos_of_nonneg_of_nonpos hv Y₀)
    linarith only [k₁,k₂,k₃,k₄]
  have hW : 1-v/2 ≤ (1-p)*F+p*G := by
    linarith only [mul_le_mul_of_nonneg_left hF hq,mul_le_mul_of_nonneg_left hG p₀]
  have hS : v*(X*(1-f)+Y*e) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv (add_nonpos
    (mul_nonpos_of_nonpos_of_nonneg X₀ (by linarith only [hp,p₁]))
    (mul_nonpos_of_nonpos_of_nonneg Y₀ (p₀.trans he)))
  have n₄ : v*(X*(1-f)+Y*e)/(1-v/2) ≤ H-p*y := by
    rw [div_le_iff₀ hw]
    rcases le_total 0 (H-p*y) with k|k
    · exact hS.trans (mul_nonneg k hw.le)
    exact n₃.trans (mul_le_mul_of_nonpos_left hW k)
  have n₅ : v/(1-v/2)*(X*(1-f)+Y*e) = v*(X*(1-f)+Y*e)/(1-v/2) := by ring
  rw [n₅]
  linarith only [n₄,s₁]

/-- Upper edge at the observation `z`: gap in `A`, mass ratio at most `t`, variances at most `v`. -/
def sharpHigh (v : ℝ) (A : Span) (t z : ℝ) : ℝ :=
  let f := lone (oddsBox A ⟨t,t⟩ z).lo
  let e := lone (oddsBox A ⟨t,t⟩ z).hi
  A.hi*e+v/(1-v/2)*(max (hiA z-min (A.lo*f*loB z) (A.hi*e*loB z)) 0*(1-f)+
    max (hiA (z-A.lo)+A.hi*(1-f)*max (hiB (max (A.hi-z) (z-A.lo))) 0) 0*e)

/-- Lower edge at the observation `z`: gap in `A`, mass ratio at least `t`, variances at most `v`. -/
def sharpLow (v : ℝ) (A : Span) (t z : ℝ) : ℝ :=
  let f := lone (oddsBox A ⟨t,t⟩ z).lo
  let e := lone (oddsBox A ⟨t,t⟩ z).hi
  let d := loB (max 0 (max (A.lo-z) (z-A.hi)))
  A.lo*f+v/(1-v/2)*(min (loA z-max (A.lo*f*hiB z) (A.hi*e*hiB z)) 0*(1-f)+
    min (loA (z-A.hi)+min (A.lo*(1-e)*d) (A.hi*(1-f)*d)) 0*e)

theorem double_equation (U V : Measure ℝ) [IsProbabilityMeasure U] [IsProbabilityMeasure V]
    (hr : 0 ≤ r) (y z : ℝ) :
    doubleH U V r y z*(ratioF U z+odds r y z*ratioF V (z-y)) =
      ratioD U z+odds r y z*(y*ratioF V (z-y)+ratioD V (z-y)) := by
  rw [doubleH_exact U V hr,D_post U,D_post V]
  ring

theorem double_order [IsProbabilityMeasure U] [IsProbabilityMeasure V]
    (hu : Narrow U v) (hv : Narrow V v) (hy : 1 ≤ y) (hr : 0 ≤ r) (hs : r ≤ s) (z : ℝ) :
    doubleH U V r y z ≤ doubleH U V s y z := by
  apply doubleH_mono hr hs
  have h₁ := (hu.strip.mean z).2
  have h₂ := (hv.strip.mean (z-y)).1
  linarith only [h₁,h₂,hy]

theorem double_high [IsProbabilityMeasure U] [IsProbabilityMeasure V]
    (hu : Narrow U v) (hv : Narrow V v) (hv' : v < 2) (hA : A.has y) (hl : 1 ≤ A.lo)
    (hr : 0 ≤ r) (ht : r ≤ t) (hz : 0 ≤ z) : doubleH U V r y z ≤ sharpHigh v A t z := by
  have t₀ := hr.trans ht
  refine (double_order hu hv (hl.trans hA.1) hr ht z).trans ?_
  obtain ⟨m,m₀,m₁,⟨_,hD⟩,hF,_⟩ := likelihood_box hu z
  obtain ⟨n,n₀,n₁,⟨_,hE⟩,_,hG⟩ := likelihood_box hv (z-y)
  rw [abs_of_nonneg hz] at hF
  have ho := odds_range (B:=⟨t,t⟩) hA ⟨le_rfl,le_rfl⟩ t₀ z
  have h₀ : 0 ≤ (oddsBox A ⟨t,t⟩ z).lo := mul_nonneg t₀ (Real.exp_pos _).le
  have h₁ : |z-y| ≤ max (A.hi-z) (z-A.lo) := abs_le.mpr
    ⟨by linarith only [hA.2,le_max_left (A.hi-z) (z-A.lo)],
      (sub_le_sub_left hA.1 _).trans (le_max_right _ _)⟩
  exact high_real hu.pos hv' (odds_nn t₀ _ _) (double_equation U V t₀ y z) (hu.lower z) (hv.lower _)
    m₀ m₁ n₀ n₁ hD hF
    (hE.trans (mul_le_mul_of_nonneg_right (hiA_mono (sub_le_sub_left hA.1 z)) n₀))
    (hG.trans (add_le_add_right (mul_le_mul_of_nonneg_right (hiB_mono (abs_nonneg _) h₁) n₀) 1))
    (lone_range h₀).1 (lone_mono h₀ ho.1) (lone_mono (h₀.trans ho.1) ho.2)
    (zero_le_one.trans hl) hA.1 hA.2

theorem double_low [IsProbabilityMeasure U] [IsProbabilityMeasure V]
    (hu : Narrow U v) (hv : Narrow V v) (hv' : v < 2) (hA : A.has y) (hl : 1 ≤ A.lo)
    (hs : 0 ≤ s) (hr : s ≤ r) (hz : 0 ≤ z) : sharpLow v A s z ≤ doubleH U V r y z := by
  refine le_trans ?_ (double_order hu hv (hl.trans hA.1) hs hr z)
  obtain ⟨m,m₀,m₁,⟨hD,_⟩,_,hF⟩ := likelihood_box hu z
  obtain ⟨n,n₀,n₁,⟨hE,_⟩,hG,_⟩ := likelihood_box hv (z-y)
  rw [abs_of_nonneg hz] at hF
  have ho := odds_range (B:=⟨s,s⟩) hA ⟨le_rfl,le_rfl⟩ hs z
  have h₀ : 0 ≤ (oddsBox A ⟨s,s⟩ z).lo := mul_nonneg hs (Real.exp_pos _).le
  have h₂ := h₀.trans (ho.1.trans ho.2)
  have h₁ : max 0 (max (A.lo-z) (z-A.hi)) ≤ |z-y| := by
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact le_trans (by linarith only [hA.1] : A.lo-z ≤ -(z-y)) (neg_le_abs _)
    exact (sub_le_sub_left hA.2 _).trans (le_abs_self _)
  exact low_real hu.pos hv' (odds_nn hs _ _) (double_equation U V hs y z) (hu.lower z) (hv.lower _)
    m₀ m₁ n₀ n₁ hD hF
    ((mul_le_mul_of_nonneg_right (loA_mono (sub_le_sub_left hA.2 z)) n₀).trans hE)
    ((add_le_add_right (mul_le_mul_of_nonneg_right (loB_mono (le_max_left _ _) h₁) n₀) 1).trans hG)
    (lone_range h₀).1 (lone_mono h₀ ho.1) (lone_mono (h₀.trans ho.1) ho.2) (lone_range h₂).2.le
    (zero_le_one.trans hl) hA.1 hA.2

theorem sharpHigh_nonneg (hv : 0 ≤ v) (hv' : v < 2) (hl : 0 ≤ A.lo) (hA : A.lo ≤ A.hi) (ht : 0 ≤ t)
    (z : ℝ) : 0 ≤ sharpHigh v A t z := by
  have h₀ : 0 ≤ (oddsBox A ⟨t,t⟩ z).lo := mul_nonneg ht (Real.exp_pos _).le
  have h₁ : 0 ≤ (oddsBox A ⟨t,t⟩ z).hi := mul_nonneg ht (Real.exp_pos _).le
  have h₂ := lone_range h₀
  have h₃ := (lone_range h₁).1
  have h₄ : 0 < 1-v/2 := by linarith only [hv']
  have h₅ : 0 ≤ 1-lone (oddsBox A ⟨t,t⟩ z).lo := by linarith only [h₂.2]
  unfold sharpHigh
  have h₆ := hl.trans hA
  positivity

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end

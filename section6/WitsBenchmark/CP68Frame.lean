/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP66SourceData_T
public import WitsBenchmark.V14PhaseEllipseStripQuadrature

@[expose] public section

-- V14NewGramAbstractSignal
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open Central Parameters V13.Flow Zone MovingPanels Phase.Ellipse Phase.Ellipse.Motion
set_option maxRecDepth 31000
set_option maxHeartbeats 15500000
set_option Elab.async false
variable {m : ℕ} {C : Fin (m+1) → Cell} {t a θ : ℝ}

structure Envelope (C : Fin (m+1) → Cell) : Prop where
  width : Trial.Widths C
  charts : ∀ i, Charted (C i)
  shift : ∀ i, |(C i).q| ≤ 0.29

theorem Envelope.travel (e : Envelope C) (ha : a ∈ Icc (0:ℝ) 1) (i : Fin (m+1)) :
    |a*(C i).q| ≤ 0.29 := by
  rw [abs_mul,abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans (e.shift i)

theorem Envelope.source (e : Envelope C) (ht : t ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) :
    Signal C t a := by
  intro i
  obtain ⟨b,P,s,hd,hv,hs,hc,he⟩ := e.charts i
  let c := C i
  let Z := fun z => Phase.Ellipse.back c.l c.r (affine (left c t) (right c t) z)
  let U := fun z => Poly.eval (Z z) s 0 P + ((a*c.q:ℝ):ℂ)
  refine ⟨U,?_,?_,?_⟩
  · have hz : Differentiable ℂ Z := by
      unfold Z Phase.Ellipse.back affine
      simp only [div_eq_mul_inv]
      fun_prop
    exact (((Poly.diff s 0 P).comp hz).add (differentiable_const _)).differentiableOn
  · intro x
    have hz : Z x = ((coordinate c (mapped (left c t) (right c t) x):ℝ):ℂ) := by
      unfold Z coordinate mapped span Phase.Ellipse.back affine
      push_cast
      ring
    unfold U
    rw [hz,
      Poly.exact_real,val,he,Complex.ofReal_add]
    rfl
  intro r
  have hz : ‖Z (jouk (circle56 r))‖ ≤ 3.5 := by
    obtain ⟨_,hl,hu,hw⟩ := e.width i
    rcases hl with h | ⟨h,vl,vr⟩
    · exact (Motion.back_radius h (Trial.motion hu ht) (Trial.motion hw ht) r).le
    unfold Z c left right cut
    rw [vl,vr,mul_zero,add_zero,add_zero]
    exact (Motion.back_fixed h r).le
  obtain ⟨h₁,h₂⟩ := Poly.checked hd hv hs hz hc
  unfold U
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    have ht' : |a*c.q| ≤ 0.29 := e.travel ha i
    linarith only [ht',h₁]
  rw [Complex.add_im,Complex.ofReal_im,add_zero]
  exact h₂.le

theorem sharpEnvelope12 (hl : 0 ≤ θ) (hr : θ ≤ 3.355) (k : Fin 32)
    {w : Fin 8 → ℝ} (hv : Short w) : Envelope (Trial.shortTrial k θ w) := by
  have ht : |Arc.argument θ| ≤ phaseA.value := phase_ellipse hl (by linarith only [hr])
  exact ⟨Trial.short_widths hl hr k hv, fun i =>
    ⟨phaseA,Arc.cells i,Arc.argument θ,by decide,by norm_num [phaseA,Axis.value],
      ht,Poly.arc i,fun _ => rfl⟩,fun i => (fixed12 hv k i).le⟩

theorem sharpEnvelopeWide (hθ : |θ-phase| ≤ 0.12) {w : Fin 11 → ℝ} (hv : Long w) :
    Envelope (Trial.wideTrial θ w) := by
  have ht : |Wide13.argument θ| ≤ phaseB.value := by
    change |(θ-phase)/0.16| ≤ _
    norm_num [phaseB,Axis.value,abs_le]
    constructor <;> linarith only [(abs_le.mp hθ).1,(abs_le.mp hθ).2]
  exact ⟨Trial.wide_width hθ hv, fun i =>
    ⟨phaseB,Wide13.cells i,Wide13.argument θ,by decide,by norm_num [phaseB,Axis.value],
      ht,Poly.wide i,fun _ => rfl⟩,fun i => (fixed13 hv i).le.trans (by norm_num)⟩

theorem sharpEnvelopeLocal (hθ : |θ-phase| ≤ 0.002) {w : Fin 11 → ℝ} (hv : Long w) :
    Envelope (Trial.localTrial θ w) := by
  have ht : |Local13.argument θ| ≤ phaseB.value := by
    apply (small_argument (hθ.trans (by norm_num))).trans
    norm_num [phaseB,Axis.value]
  exact ⟨Trial.local_width hθ hv, fun i =>
    ⟨phaseB,Local13.cells i,Local13.argument θ,by decide,by norm_num [phaseB,Axis.value],
      ht,Poly.central i,fun _ => rfl⟩,fun i => (fixed13 hv i).le.trans (by norm_num)⟩

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end

-- V14NewGramAbstractCompact
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Envelope
open Central Parameters V13.Flow Zone
set_option maxRecDepth 26000
set_option maxHeartbeats 8500000
set_option Elab.async false
variable {m : ℕ} {C : Fin (m+1) → Cell} {a x y : ℝ} {p : Parameters} {i : Fin (m+1)}

theorem distance (e : Envelope C) (i : Fin (m+1)) :
    3.5 < (C i).r - (C i).l := by
  rcases (e.width i).2.1 with h|h
  · exact lt_trans (by norm_num) h
  exact h.1

theorem width_lower (e : Envelope C) (ha : a ∈ Icc (0:ℝ) 1) (i : Fin (m+1)) :
    2.6 < right (C i) a - left (C i) a := by
  obtain ⟨_,_,hu,hv⟩ := e.width i
  unfold left right cut
  linarith only [e.distance i,(abs_le.mp (Trial.motion hu ha)).2,(abs_le.mp (Trial.motion hv ha)).1]

theorem argument (e : Envelope C) (ha : a ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (left (C i) a) (right (C i) a)) :
    |coordinate (C i) x| ≤ 1.3 := by
  obtain ⟨_,_,hu,hv⟩ := e.width i
  have h := e.distance i
  have hd : 0 < (C i).r - (C i).l := by linarith only [h]
  rw [coordinate,abs_le,le_sub_iff_add_le,le_div_iff₀ hd,sub_le_iff_le_add,div_le_iff₀ hd]
  unfold left right cut at hx
  constructor
  · linarith only [hx.1,h,(abs_le.mp (Trial.motion hu ha)).1]
  linarith only [hx.2,h,(abs_le.mp (Trial.motion hv ha)).2]

theorem value (e : Envelope C) (ha : a ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (left (C i) a) (right (C i) a)) :
    |val (C i) a x| ≤ 50 := by
  obtain ⟨b,P,s,hd,hv,hs,hc,he⟩ := e.charts i
  have hz : ‖(coordinate (C i) x:ℂ)‖ ≤ 3.5 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (e.argument ha hx).trans (by norm_num)
  have hh := (Poly.checked hd hv hs hz hc).1
  rw [Poly.exact_real,Complex.norm_real,Real.norm_eq_abs] at hh
  rw [val,he,Outer.trial]
  exact (abs_add_le _ _).trans ((add_le_add hh.le (e.travel ha i)).trans (by norm_num))

theorem variation (e : Envelope C) (ha : a ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (left (C i) a) (right (C i) a))
    (hy : y ∈ Icc (left (C i) a) (right (C i) a)) (hxy : |x-y| ≤ 0.01) :
    |val (C i) a x - val (C i) a y| ≤ 0.002 := by
  obtain ⟨b,P,s,hd,hv,hs,hc,he⟩ := e.charts i
  have h := e.distance i
  have hp : 0 < (C i).r - (C i).l := by linarith only [h]
  have hu : |coordinate (C i) x - coordinate (C i) y| ≤ 0.006 := by
    rw [coordinate,coordinate,sub_sub_sub_cancel_right,←sub_div,←mul_sub,
      sub_sub_sub_cancel_right,abs_div,abs_mul,abs_of_pos hp,
      abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ hp]
    linarith only [h,hxy]
  rw [val,val,add_sub_add_right_eq_sub,he,he]
  refine (Poly.close hd hv hs (e.argument ha hx) (e.argument ha hy) hc).trans ?_
  linarith only [hu]

theorem window (e : Envelope C) (hp : p.σ = 5) (ha : a ∈ Icc (0:ℝ) 1) :
    V13.Flow.Window C (dens p) 67 a := by
  refine ⟨by norm_num,fun i => (e.width.moved ha i).1,?_⟩
  intro i x hx
  have hc : |dens p x| ≤ 0.08 := by
    rw [abs_of_pos (show 0 < dens p x from gaussianPDFReal_pos _ _ _ p.Vpos),dens_eq hp]
    refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)).trans ?_
    · linarith only [sq_nonneg x]
    linarith only [Gap.Lift.normal_high]
  obtain ⟨_,_,hl,hr⟩ := e.width i
  obtain ⟨hu,hw⟩ := e.width.moved ha i
  rw [sizeAt,abs_of_pos (sub_pos.mpr hu)]
  linarith only [e.shift i,hl,hr,hw,e.value ha hx,hc]

theorem posterior (e : Envelope C) (hp : p.σ = 5) (ha : a ∈ Icc (0:ℝ) 1) (y : ℝ) :
    |postAt C (dens p) a y| ≤ 67 :=
  receiver_bound (continuous_dens hp) (fun _ => gaussianPDFReal_pos _ _ _ p.Vpos)
    (e.window hp ha) y

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Envelope

end
end

-- V14NewGramAbstractRatio
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Envelope
open Central Parameters V13.Flow V11 Zone
set_option maxRecDepth 26000
set_option maxHeartbeats 9500000
set_option Elab.async false
variable {m n : ℕ} {C : Fin (m+1) → Cell} {a x u t z L : ℝ} {p : Parameters} {i : Fin (m+1)}
    {sel : Fin n → Fin m} {c v : Fin n → ℝ}

def growth (y : ℝ) := Real.exp (0.004*(|y|+50))

theorem growth_pos (y : ℝ) : 0 < growth y := Real.exp_pos _

theorem ratio_bell (hu : |u| ≤ 50) (ht : |t| ≤ 50) (hd : |u-t| ≤ 0.002) (y : ℝ) :
    gauss (y-u) ≤ growth y * gauss (y-t) := by
  have hs : |y-(u+t)/2| ≤ |y|+50 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_add_le u t,hu,ht]
  have he : (u-t)*(y-(u+t)/2) ≤ 0.002*(|y|+50) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hd hs (abs_nonneg _) (by norm_num)
  rw [gauss,gauss,growth,mul_left_comm (Real.exp _),←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [he,abs_nonneg y])) norm_pos.le

theorem radius (r : Grid C sel c v) (b : Partition L C (edges C)) (hL : L ≤ 50)
    (ha : a ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (left (C i) a) (right (C i) a)) :
    |x| ≤ 50 := by
  have h := ascending r b ha
  rw [abs_le]
  constructor
  · refine (neg_le_neg hL).trans (le_trans ?_ hx.1)
    rw [←b.start a,←b.left]
    exact h (Fin.zero_le _)
  refine hx.2.trans (le_trans ?_ hL)
  rw [←b.stop a,←b.right]
  exact h (Fin.le_last _)

theorem source_id (hp : p.σ = 5) (x : ℝ) :
    dens p x = V13.FixedPath.sourcePdf x := by
  rw [dens_eq hp,neg_div]
  rfl

theorem point (e : Envelope C) (hp : p.σ = 5) (r : Grid C sel c v)
    (b : Partition L C (edges C)) (hL : L ≤ 50) (ha : a ∈ Icc (0:ℝ) 1)
    (hz : z ∈ Icc (left (C i) a) (right (C i) a))
    (hx : x ∈ Icc (left (C i) a) (right (C i) a)) (hd : |x-z| ≤ 0.01) (y : ℝ) :
    V13.Flow.density (C i) (dens p) y 0 a z ≤
      1.25*growth y * V13.Flow.density (C i) (dens p) y 0 a x := by
  have hs : dens p z ≤ 1.25 * dens p x := by
    rw [source_id hp,source_id hp]
    linarith only [Phase.Ellipse.peak_floor (radius r b hL ha hz)
      (radius r b hL ha hx) (hd.trans (by norm_num))]
  have hu := ratio_bell (e.value ha hz) (e.value ha hx)
    (e.variation ha hz hx ((abs_sub_comm _ _).trans_le hd)) y
  simp only [V13.Flow.density,zed,mul_zero,add_zero]
  have h₁ : 0 < gauss (y-val (C i) a z) := mul_pos norm_pos (Real.exp_pos _)
  exact (mul_le_mul hu hs (gaussianPDFReal_pos _ _ _ p.Vpos).le (h₁.le.trans hu)).trans_eq
    (by ring)

theorem positive (e : Envelope C) (_hp : p.σ = 5) (ha : a ∈ Icc (0:ℝ) 1)
    (i : Fin (m+1)) (y : ℝ) : 0 ≤ slab (C i) (V13.Flow.density (C i) (dens p) y 0) a := by
  apply intervalIntegral.integral_nonneg (e.width.moved ha i).1.le
  exact fun x _ => (mul_pos (mul_pos norm_pos (Real.exp_pos _))
    (gaussianPDFReal_pos _ _ _ p.Vpos)).le

theorem terminal (e : Envelope C) (hp : p.σ = 5) (r : Grid C sel c v)
    (b : Partition L C (edges C)) (hL : L ≤ 50) (ha : a ∈ Icc (0:ℝ) 1)
    (hz : z = left (C i) a ∨ z = right (C i) a) (y : ℝ) :
    V13.Flow.density (C i) (dens p) y 0 a z ≤
      125*growth y * V13.Flow.total C (dens p) y 0 a := by
  obtain ⟨hz',l,h₁,h₂,h₃⟩ := Phase.Ellipse.edge_slice
    (le_trans (by norm_num) (e.width_lower ha i).le) hz
  let f := V13.Flow.density (C i) (dens p) y 0 a
  have hf : Continuous f := continuous_slice (density_cont _ (continuous_dens hp) _ _) _
  have hpos (x) : 0 ≤ f x := (mul_pos (mul_pos norm_pos (Real.exp_pos _))
    (gaussianPDFReal_pos _ _ _ p.Vpos)).le
  have h₀ : l ≤ l+0.01 := by linarith
  have hr : ∀ x ∈ Icc l (l+0.01), f z ≤ 1.25*growth y*f x := by
    intro x hx
    exact e.point hp r b hL ha hz' ⟨h₁.trans hx.1,hx.2.trans h₂⟩ (h₃ x hx) y
  have ht := intervalIntegral.integral_mono_on (μ:=volume) h₀
    (f:=fun _ => f z) (g:=fun x => 1.25*growth y*f x)
    (continuous_const.intervalIntegrable _ _) ((continuous_const.mul hf).intervalIntegrable _ _) hr
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at ht
  have he := intervalIntegral.integral_mono_interval h₁ h₀ h₂
    (show 0 ≤ᵐ[volume.restrict (Ioc (left (C i) a) (right (C i) a))] f from
      Filter.Eventually.of_forall hpos)
    (hf.intervalIntegrable _ _)
  have hs : slab (C i) (V13.Flow.density (C i) (dens p) y 0) a ≤ V13.Flow.total C (dens p) y 0 a :=
    Finset.single_le_sum (f:=fun k => slab (C k) (V13.Flow.density (C k) (dens p) y 0) a)
      (fun k _ => e.positive hp ha k y) (Finset.mem_univ i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) (growth_pos y).le))
  change f z ≤ 125*growth y * ∫ x in left (C i) a..right (C i) a, f x
  linarith only [ht,mul_le_mul_of_nonneg_left he (growth_pos y).le]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Envelope

end
end

-- V14NewGramAbstractTranslated
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial
set_option maxRecDepth 32000
set_option maxHeartbeats 25000000
set_option Elab.async false
variable {m n : ℕ} {b : Axis} {q : ℕ} {R : List ℤ} {s θ : ℝ}
    {X : Fin (m+2) → List ℤ} {P : Fin (m+1) → Outer.Polynomial}

def r12 : List ℤ := [1317849849407312664000,1317849849407312664000]
def rWide : List ℤ := [0,128000000000000000000]
def rLocal : List ℤ := [0,3200000000000000000]

theorem shift12 (θ : ℝ) : curve r12 (Arc.argument θ) = θ := by
  norm_num [curve,r12,Arc.argument,evaluate,cheb,ordinate,scale]
  ring

theorem shiftWide (θ : ℝ) : curve rWide (Wide13.argument θ) = θ-phase := by
  norm_num [curve,rWide,Wide13.argument,evaluate,cheb,ordinate,scale,phase]

theorem shiftLocal (θ : ℝ) : curve rLocal (Local13.argument θ) = θ-phase := by
  norm_num [curve,rLocal,Local13.argument,evaluate,cheb,ordinate,scale,phase]

def checked (b : Axis) (q : ℕ) (R : List ℤ)
    (X : Fin (m+2) → List ℤ) (P : Fin (m+1) → Outer.Polynomial) (i : Fin (m+1)) :=
  let c := (P i).headD []
  valid b cellB 230 (P i) &&
    Outer.lower b q (-448600) (minus c R) &&
    Outer.lower b q (-448600) (minus R c) &&
    Outer.lower b q (-81000) (minus (X i.castSucc) c) &&
    Outer.lower b q (-81000) (minus c (X i.succ)) &&
    (if i = 0 then Outer.lower b q 392000 (minus R c) else true) &&
    (if i = Fin.last m then Outer.lower b q 392000 (minus c R) else true)

theorem arc : ∀ i, checked phaseA 10454 r12 Arc.cuts Arc.cells i = true := by decide +kernel
theorem broad : ∀ i, checked phaseB 7500 rWide Wide13.cuts Wide13.cells i = true := by
  decide +kernel
theorem central : ∀ i, checked phaseB 7500 rLocal Local13.cuts Local13.cells i = true := by
  decide +kernel

structure Centers (d : Fin (m+2) → ℝ) (P : Fin (m+1) → Outer.Polynomial) (s r : ℝ) : Prop where
  translated : ∀ i, |Outer.center (P i) s-r| < 44.86
  sites : ∀ i : Fin (m+1), Outer.center (P i) s - d i.castSucc < 8.1 ∧ d i.succ - Outer.center (P i) s < 8.1
  neg : Outer.center (P 0) s - r < -39.2
  pos : 39.2 < Outer.center (P (Fin.last m)) s - r
  spread : ∀ i x, |x| ≤ 1.14 → |Outer.trial (P i) s x-Outer.center (P i) s| < 0.23

theorem centers (hd : 0 < b.d) (ha : 1 ≤ b.value) (ht : |s| ≤ b.value)
    (hq : |s| ≤ (q:ℝ)/10000) (h : ∀ i, checked b q R X P i = true) :
    Centers (fun i => curve (X i) s) P s (curve R s) := by
  have test {x y : List ℤ} {k : ℤ} (hk : Outer.lower b q k (minus x y) = true) :
      (k:ℝ)/10000 < curve x s - curve y s := by
    rw [← curve_minus]
    exact lower_curve hd ha ht hq hk
  simp only [checked,Bool.and_eq_true] at h
  constructor
  · intro i
    obtain ⟨⟨⟨⟨⟨⟨_,h₁⟩,h₂⟩,_⟩,_⟩,_⟩,_⟩ := h i
    have hb := test h₁
    have hc := test h₂
    norm_num only at hb hc
    change |curve ((P i).headD []) s - curve R s| < _
    rw [abs_lt]
    constructor <;> linarith only [hb,hc]
  · intro i
    obtain ⟨⟨⟨⟨_,h₁⟩,h₂⟩,_⟩,_⟩ := h i
    have hb := test h₁
    have hc := test h₂
    norm_num only at hb hc
    unfold Outer.center
    unfold curve at *
    constructor <;> linarith only [hb,hc]
  · have h₁ := (h 0).1.2
    rw [if_pos rfl] at h₁
    have hb := test h₁
    norm_num only at hb
    change curve ((P 0).headD []) s - curve R s < _
    linarith only [hb]
  · have h₁ := (h (Fin.last m)).2
    rw [if_pos rfl] at h₁
    have hb := test h₁
    norm_num only at hb
    change _ < curve ((P (Fin.last m)).headD []) s - curve R s
    linarith only [hb]
  intro i x hx
  have hu := profile_radius (h i).1.1.1.1.1.1 ha (by norm_num [cellB,Axis.value]) ht
    (show |x| ≤ cellB.value by norm_num [cellB,Axis.value] at hx ⊢; exact hx)
  exact hu.trans_eq (by norm_num)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractRange
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial
set_option maxRecDepth 32000
set_option maxHeartbeats 14500000
set_option Elab.async false
variable {m n : ℕ} {s r t a x θ : ℝ} {d : Fin (m+2) → ℝ}
    {P : Fin (m+1) → Outer.Polynomial} {C : Fin (m+1) → Cell} {i : Fin (m+1)}

def RealCell (c : Cell) (r a x : ℝ) := val c a x - r

structure Ranges (C : Fin (m+1) → Cell) (r : ℝ) : Prop where
  support : ∀ i t, t ∈ Icc (0:ℝ) 1 → ∀ x ∈ Icc (left (C i) t) (right (C i) t),
    ∀ a ∈ Icc (0:ℝ) 1, |RealCell (C i) r a x| < 45.4 ∧ |val (C i) a x - x| < 9.1 ∧
      (i = 0 → RealCell (C i) r a x < -38.6) ∧
      (i = Fin.last m → 38.6 < RealCell (C i) r a x)
  variation : ∃ j : Fin (m+1) → ℝ, ∀ i t, t ∈ Icc (0:ℝ) 1 →
    ∀ x ∈ Icc (left (C i) t) (right (C i) t),
    ∀ a : ℝ, |RealCell (C i) r a x - (j i+a*(C i).q)| < 0.23

theorem argument (e : Envelope C) (ht : t ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (left (C i) t) (right (C i) t)) :
    |coordinate (C i) x| ≤ 1.14 := by
  obtain ⟨_,hw,hu,hv⟩ := e.width i
  have hd := lt_trans (by norm_num : (0:ℝ) < 3.5) (e.distance i)
  rw [coordinate,abs_le,le_sub_iff_add_le,le_div_iff₀ hd,sub_le_iff_le_add,div_le_iff₀ hd]
  unfold left right cut at hx
  rcases hw with h | ⟨h,hl,hr⟩
  · constructor
    · linarith only [hx.1,h,(abs_le.mp (Trial.motion hu ht)).1]
    linarith only [hx.2,h,(abs_le.mp (Trial.motion hv ht)).2]
  rw [hl,hr,mul_zero,add_zero,add_zero] at hx
  constructor <;> linarith only [hx.1,hx.2,h]

theorem Centers.ranges (h : Centers d P s r) (e : Envelope C)
    (hl : ∀ i, (C i).l = d i.castSucc) (hr : ∀ i, (C i).r = d i.succ)
    (he : ∀ i x, (C i).u x = Outer.trial (P i) s (coordinate (C i) x)) :
    Ranges C r := by
  have H (i : Fin (m+1)) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
      (x : ℝ) (hx : x ∈ Icc (left (C i) t) (right (C i) t)) :
      |(C i).u x - Outer.center (P i) s| < 0.23 := by
    rw [he]
    exact h.spread i _ (argument e ht hx)
  refine ⟨?_,fun i => Outer.center (P i) s-r,?_⟩
  · intro i t ht x hx a ha
    obtain ⟨hp,hq⟩ := abs_lt.mp (H i t ht x hx)
    obtain ⟨hs,hu⟩ := abs_le.mp (e.travel ha i)
    obtain ⟨hm,hv⟩ := abs_lt.mp (h.translated i)
    simp only [RealCell,val]
    refine ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,?_,?_,?_⟩
    · obtain ⟨ha',hb'⟩ := h.sites i
      rw [←hl] at ha'
      rw [←hr] at hb'
      have hj := (abs_le.mp (Trial.motion (e.width i).2.2.1 ht)).1
      have hk := (abs_le.mp (Trial.motion (e.width i).2.2.2 ht)).2
      unfold left right cut at hx
      rw [abs_lt]
      constructor <;> linarith only [ha',hb',hp,hq,hs,hu,hj,hk,hx.1,hx.2]
    · rintro rfl
      linarith only [hq,hu,h.neg]
    rintro rfl
    linarith only [hp,hs,h.pos]
  intro i t ht x hx a
  rw [RealCell,val,show (C i).u x + a*(C i).q-r-(Outer.center (P i) s-r+a*(C i).q) =
      (C i).u x-Outer.center (P i) s by ring]
  exact H i t ht x hx

theorem ranges12 (hl : 0 ≤ θ) (hr : θ ≤ 3.355) (k : Fin 32)
    {w : Fin 8 → ℝ} (hv : Short w) : Ranges (shortTrial k θ w) θ := by
  have ht : |Arc.argument θ| ≤ phaseA.value := phase_ellipse hl (by linarith only [hr])
  have h := centers (b:=phaseA) (q:=10454) (by decide) (by norm_num [phaseA,Axis.value]) ht
    (ht.trans (by norm_num [phaseA,Axis.value])) arc
  rw [shift12] at h
  exact h.ranges (sharpEnvelope12 hl hr k hv) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

theorem rangesWide (hθ : |θ-phase| ≤ 0.12) {w : Fin 11 → ℝ} (hv : Long w) :
    Ranges (wideTrial θ w) (θ-phase) := by
  have ht : |Wide13.argument θ| ≤ 0.75 := by
    change |(θ-phase)/0.16| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.16),div_le_iff₀ (by norm_num)]
    linarith only [hθ]
  have h := centers (b:=phaseB) (q:=7500) (by decide) (by norm_num [phaseB,Axis.value])
    (ht.trans (by norm_num [phaseB,Axis.value])) (ht.trans (by norm_num)) broad
  rw [shiftWide] at h
  exact h.ranges (sharpEnvelopeWide hθ hv) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

theorem rangesLocal (hθ : |θ-phase| ≤ 0.002) {w : Fin 11 → ℝ} (hv : Long w) :
    Ranges (localTrial θ w) (θ-phase) := by
  have ht := small_argument (hθ.trans (by norm_num))
  have h := centers (b:=phaseB) (q:=7500) (by decide) (by norm_num [phaseB,Axis.value])
    (ht.trans (by norm_num [phaseB,Axis.value])) (ht.trans (by norm_num)) central
  rw [shiftLocal] at h
  exact h.ranges (sharpEnvelopeLocal hθ hv) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractNearest
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V13.FixedPath Phase.Ellipse.Motion
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000
set_option Elab.async false
variable {m : ℕ} {x l r : ℝ}

theorem short_interval (hl : 2.6 < r-l) (hx : x ∈ Icc l r) :
    ∃ u, l ≤ u ∧ u+0.003 ≤ r ∧ ∀ z ∈ Icc u (u+0.003), |z-x| ≤ 0.003 := by
  by_cases h : x+0.003 ≤ r
  · refine ⟨x,hx.1,h,?_⟩
    intro z hz
    rw [abs_le];constructor <;> linarith only [hz.1,hz.2]
  refine ⟨x-0.003,by linarith only [h,hl],by linarith only [hx.2],?_⟩
  intro z hz
  rw [abs_le];constructor <;> linarith only [hz.1,hz.2]

theorem node_inside (hl : l < r) (k : Fin 48) :
    mapped l r (ruleNode k) ∈ Icc l r := by
  have hh : 0 < span l r := half_pos (sub_pos.mpr hl)
  have hu := mul_lt_mul_of_pos_left (nodes k).2 hh
  rw [mul_one] at hu
  have hs : |span l r * ruleNode k| < span l r := by rw [abs_mul,abs_of_pos hh]; exact hu
  unfold mapped
  unfold span at *
  constructor <;> linarith only [(abs_lt.mp hs).1,(abs_lt.mp hs).2,hl]

theorem terminal_nodes (hl : l < r) (hu : r-l < 13.1) :
    mapped l r (ruleNode 0)-l < 0.009 ∧ r-mapped l r (ruleNode 47) < 0.009 := by
  have hh : 0 < span l r := half_pos (sub_pos.mpr hl)
  have ht := mul_lt_mul_of_pos_left Phase.Ellipse.Motion.endpoints.1 hh
  have hs := mul_lt_mul_of_pos_left Phase.Ellipse.Motion.endpoints.2 hh
  unfold mapped at *
  unfold span at *
  constructor <;> linarith only [hu,ht,hs]

theorem nearest (hl : l < r) (hu : r-l < 13.1) (hx : x ∈ Icc l r) :
    ∃ k, |mapped l r (ruleNode k)-x| < 13.1/52 := by
  obtain ⟨he,hf⟩ := terminal_nodes hl hu
  by_cases h : mapped l r (ruleNode 0) < x
  · by_cases h' : x ≤ mapped l r (ruleNode 47)
    · obtain ⟨k,hu₁,hu₂⟩ := crossing (B:=fun i : Fin (47+1) => mapped l r (ruleNode i)) h h'
      have hh : 0 < span l r := half_pos (sub_pos.mpr hl)
      have hs := mul_lt_mul_of_pos_left (rule_steps k).2 hh
      have hw : mapped l r (ruleNode k.succ) - mapped l r (ruleNode k.castSucc) < 13.1/26 := by
        unfold mapped at *
        unfold span at *
        linarith only [hs,hu]
      by_cases hb : x-mapped l r (ruleNode k.castSucc) < 13.1/52
      · refine ⟨k.castSucc,?_⟩
        rw [abs_of_nonpos (sub_nonpos.mpr hu₁)]
        linarith only [hb]
      refine ⟨k.succ,?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hu₂)]
      linarith only [hw,hb]
    exact ⟨47,abs_lt.mpr ⟨by linarith only [hf,hx.2],by linarith only [h']⟩⟩
  exact ⟨0,abs_lt.mpr ⟨by linarith only [h],by linarith only [he,hx.1]⟩⟩

theorem sum_minimum : 1.99 ≤ ∑ j, ruleCoeff j := by
  have hm := (abs_lt.mp (rule_moments 0 (by decide))).1
  rw [monomial_exact] at hm
  unfold discreteW at hm
  simp only [pow_zero,mul_one] at hm
  norm_num [targetMoment] at hm
  linarith only [hm]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractEvidence
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath Phase.Ellipse.Motion
set_option maxRecDepth 32000
set_option maxHeartbeats 11500000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a x y L : ℝ}
    {d v : Fin n → ℝ} {sel : Fin n → Fin m} {i : Fin (m+1)}

structure Frame (p : Parameters) (C : Fin (m+1) → Cell) (r a : ℝ) : Prop where
  sigma : p.σ = 5
  envelope : Envelope C
  bounds : Ranges C r
  time : a ∈ Icc (0:ℝ) 1
  source : ∀ i x, x ∈ Icc (left (C i) a) (right (C i) a) → |x| ≤ 50
  full : ∀ y : ℝ, |y| ≤ 40 → ∃ i, y+r ∈ Icc (left (C i) a) (right (C i) a)

theorem frame (hp : p.σ = 5) (h : Grid C sel d v) (e : Envelope C)
    (w : Ranges C r) (ha : a ∈ Icc (0:ℝ) 1)
    (h₀ : (C 0).l = -L) (h₁ : (C (Fin.last m)).r = L) (hL : L ≤ 50)
    (hr : 40 + |r| < L) : Frame p C r a := by
  have b := partition h h₀ h₁
  refine ⟨hp,e,w,ha,fun _ _ hx => Envelope.radius h b hL ha hx,?_⟩
  intro y hy
  have hu := (abs_lt.mp ((abs_add_le y r).trans_lt ((add_le_add hy le_rfl).trans_lt hr)))
  obtain ⟨i,hi⟩ := crossing (B:=edges C a) ((b.start a).trans_lt hu.1) (hu.2.le.trans_eq (b.stop a).symm)
  rw [b.left,b.right] at hi
  exact ⟨i,hi⟩

def atom (p : Parameters) (c : Cell) (a r y : ℝ) :=
  V13.Flow.density c (dens p) (y+r) 0 a

def part (p : Parameters) (c : Cell) (a r y : ℝ) (disc : Bool) :=
  let l := left c a
  let u := right c a
  if disc then
    ∑ k, ruleCoeff k * (span l u * atom p c a r y (mapped l u (ruleNode k)))
  else ∫ x in l..u, atom p c a r y x

def evidence (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ) (disc : Bool) :=
  ∑ i, part p (C i) a r y disc

theorem exact_id (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ) :
    evidence p C a r y false = V13.Flow.total C (dens p) (y+r) 0 a := rfl

theorem atom_pos (p : Parameters) (c : Cell) (a r y x : ℝ) : 0 < atom p c a r y x :=
  mul_pos (mul_pos norm_pos (Real.exp_pos _)) (gaussianPDFReal_pos _ _ _ p.Vpos)

theorem atom_cont (hp : p.σ = 5) (c : Cell) (a r y : ℝ) : Continuous (atom p c a r y) :=
  continuous_slice (density_cont _ (continuous_dens hp) _ _) _

theorem atom_floor {u : ℝ} (hp : p.σ = 5) (hz : |x| ≤ 50)
    {c : Cell} (hu : (y-RealCell c r a x)^2/2 ≤ u) :
    0.03*Real.exp (-50-u) ≤ atom p c a r y x := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at hh
  have he : 0.03 ≤ unitFactor*((Real.sqrt (2*Real.pi))⁻¹/5) := by
    unfold unitFactor
    nlinarith only [Gap.Lift.normal_low]
  unfold RealCell at hu
  rw [atom,V13.Flow.density,zed,mul_zero,add_zero,gauss,dens_eq hp,mul_mul_mul_comm,←Real.exp_add]
  refine mul_le_mul he (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    (le_trans (by norm_num) he)
  linarith only [hu,hh]

theorem Frame.ordered (h : Frame p C r a) (i : Fin (m+1)) :
    left (C i) a < right (C i) a := (h.envelope.width.moved h.time i).1

theorem Frame.span_bound (h : Frame p C r a) (i : Fin (m+1)) :
    1.3 ≤ span (left (C i) a) (right (C i) a) := by
  unfold span
  linarith only [h.envelope.width_lower h.time i]

theorem Frame.single (h : Frame p C r a) (i : Fin (m+1)) (y : ℝ) (disc : Bool) :
    part p (C i) a r y disc ≤ evidence p C a r y disc := by
  refine Finset.single_le_sum (f:=fun j => part p (C j) a r y disc) ?_ (Finset.mem_univ i)
  intro j _
  cases disc
  · exact h.envelope.positive h.sigma h.time j (y+r)
  unfold part
  simp only [if_true]
  refine Finset.sum_nonneg fun k _ => ?_
  exact mul_nonneg (le_trans (by norm_num) (nodes k).1.le)
    (mul_nonneg (le_trans (by norm_num) (h.span_bound j)) (atom_pos ..).le)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractFloor
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath Phase.Ellipse.Motion
set_option maxRecDepth 32000
set_option maxHeartbeats 11500000
set_option Elab.async false
variable {m : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a x y u : ℝ} {i : Fin (m+1)}

theorem Frame.interval (h : Frame p C r a) (hl : left (C i) a ≤ x)
    (hr : x+u ≤ right (C i) a) (hu : 0 ≤ u) {b : ℝ}
    (hb : ∀ z ∈ Icc x (x+u), b ≤ atom p (C i) a r y z) :
    u*b ≤ part p (C i) a r y false := by
  have h₀ := le_add_of_nonneg_right (a:=x) hu
  have hc := atom_cont h.sigma (C i) a r y
  have he := intervalIntegral.integral_mono_on (μ:=volume) h₀
    (f:=fun _ => b) (g:=atom p (C i) a r y)
    (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _) hb
  rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] at he
  exact he.trans (intervalIntegral.integral_mono_interval hl h₀ hr
    (Filter.Eventually.of_forall (fun z => (atom_pos p (C i) a r y z).le))
    (hc.intervalIntegrable _ _))

theorem Frame.taken (h : Frame p C r a) (k : Fin 48) (i : Fin (m+1)) (y : ℝ) :
    0.003*atom p (C i) a r y (mapped (left (C i) a) (right (C i) a) (ruleNode k))
      ≤ part p (C i) a r y true := by
  let l := left (C i) a
  let b := right (C i) a
  let f := fun j => atom p (C i) a r y (mapped l b (ruleNode j))
  have hn : 0 ≤ span l b := le_trans (by norm_num) (h.span_bound i)
  refine le_trans ?_ (Finset.single_le_sum (s:=Finset.univ)
    (f:=fun j => ruleCoeff j*(span l b*f j))
    (fun j _ => mul_nonneg (le_trans (by norm_num) (nodes j).1.le)
      (mul_nonneg hn (atom_pos ..).le)) (Finset.mem_univ k))
  change 0.003*f k ≤ ruleCoeff k*(span l b*f k)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_trans (by norm_num)
    (mul_le_mul (nodes k).1.le (h.span_bound i) (by norm_num)
      (le_trans (by norm_num) (nodes k).1.le))) (atom_pos ..).le

theorem near_scalar : Real.exp (-106) < 0.003*(0.03*Real.exp (-50-45)) := by
  have he := exp_lower_nat 11
  norm_num at he
  rw [show (-50-45:ℝ) = 11 + (-106) by norm_num,Real.exp_add,←mul_assoc,←mul_assoc]
  exact lt_mul_of_one_lt_left (Real.exp_pos _) (by linarith only [he])

theorem Frame.central_point (h : Frame p C r a)
    (hx : x ∈ Icc (left (C i) a) (right (C i) a)) (hd : |x-(y+r)| ≤ 0.26) :
    0.03*Real.exp (-50-45) ≤ atom p (C i) a r y x := by
  have hw := (h.bounds.support i a h.time x hx a h.time).2.1
  have he : |y-RealCell (C i) r a x| ≤ 9.4 := by
    rw [RealCell,abs_le]
    constructor <;> linarith only [(abs_lt.mp hw).1,(abs_lt.mp hw).2,
      (abs_le.mp hd).1,(abs_le.mp hd).2]
  have hu := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hu
  exact atom_floor h.sigma (h.source i x hx) (by linarith only [hu])

theorem Frame.inner (h : Frame p C r a) (hy : |y| ≤ 40) (disc : Bool) :
    Real.exp (-106) < evidence p C a r y disc := by
  obtain ⟨i,hx⟩ := h.full y hy
  refine near_scalar.trans_le (le_trans ?_ (h.single i y disc))
  cases disc
  · obtain ⟨u,h₁,h₂,h₃⟩ := short_interval (h.envelope.width_lower h.time i) hx
    refine h.interval h₁ h₂ (by norm_num) ?_
    intro z hz
    exact h.central_point ⟨h₁.trans hz.1,hz.2.trans h₂⟩ ((h₃ z hz).trans (by norm_num))
  obtain ⟨k,hk⟩ := nearest (h.ordered i) (h.envelope.width.moved h.time i).2 hx
  exact (mul_le_mul_of_nonneg_left (h.central_point (node_inside (h.ordered i) k)
    (hk.le.trans (by norm_num))) (by norm_num : (0:ℝ) ≤ 0.003)).trans (h.taken k i y)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractFull
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath Phase.Ellipse.Motion Trial
set_option maxRecDepth 34000
set_option maxHeartbeats 12500000
set_option Elab.async false
variable {m : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a x y u θ : ℝ} {i : Fin (m+1)}

theorem Frame.uniform (h : Frame p C r a) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ z ∈ Icc (left (C i) a) (right (C i) a), B ≤ atom p (C i) a r y z)
    (disc : Bool) : B ≤ part p (C i) a r y disc := by
  have hs := h.span_bound i
  cases disc
  · have hr : left (C i) a + 1 ≤ right (C i) a := by
      unfold span at hs; linarith only [hs]
    exact (one_mul B).symm.trans_le (h.interval le_rfl hr zero_le_one
      (fun z hz => hb z ⟨hz.1,hz.2.trans hr⟩))
  have hw : (1:ℝ) ≤ ∑ k, ruleCoeff k := le_trans (by norm_num) sum_minimum
  refine le_trans (le_mul_of_one_le_left hB hw) ?_
  rw [Finset.sum_mul]
  unfold part
  simp only [if_true]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_
    (le_trans (by norm_num) (nodes k).1.le)
  exact (hb _ (node_inside (h.ordered i) k)).trans
    (le_mul_of_one_le_left (atom_pos ..).le (le_trans (by norm_num) hs))

theorem distant_scalar : Real.exp (-235) < 0.03*Real.exp (-50-178) := by
  have he := exp_lower_nat 7
  norm_num at he
  rw [show (-50-178:ℝ) = 7 + (-235) by norm_num,Real.exp_add,←mul_assoc]
  exact lt_mul_of_one_lt_left (Real.exp_pos _) (by linarith only [he])

theorem Frame.terminal (h : Frame p C r a) (hy : |y| ≤ 57.45)
    (hc : (i=0 ∧ y ≤ -40) ∨ (i=Fin.last m ∧ 40 ≤ y))
    (hx : x ∈ Icc (left (C i) a) (right (C i) a)) :
    0.03*Real.exp (-50-178) ≤ atom p (C i) a r y x := by
  obtain ⟨hb,_,hl,hr⟩ := h.bounds.support i a h.time x hx a h.time
  have he : |y-RealCell (C i) r a x| ≤ 18.85 := by
    rw [abs_le]
    rcases hc with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · constructor <;> linarith only [hl h₁,h₂,(abs_le.mp hy).1,(abs_lt.mp hb).1]
    constructor <;> linarith only [hr h₁,h₂,(abs_le.mp hy).2,(abs_lt.mp hb).2]
  have hu := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hu
  exact atom_floor h.sigma (h.source i x hx) (by linarith only [hu])

theorem Frame.outer (h : Frame p C r a) (hy : |y| ≤ 57.45) (disc : Bool) :
    Real.exp (-235) < evidence p C a r y disc := by
  by_cases hc : |y| ≤ 40
  · exact (Real.exp_lt_exp.mpr (by norm_num : (-235:ℝ) < -106)).trans (h.inner hc disc)
  have ht : ∃ i : Fin (m+1), (i=0 ∧ y ≤ -40) ∨ (i=Fin.last m ∧ 40 ≤ y) := by
    rw [abs_le,not_and_or] at hc
    rcases hc with h₁|h₁
    · exact ⟨0,Or.inl ⟨rfl,le_of_not_ge h₁⟩⟩
    exact ⟨Fin.last m,Or.inr ⟨rfl,le_of_not_ge h₁⟩⟩
  obtain ⟨i,hi⟩ := ht
  refine distant_scalar.trans_le (le_trans ?_ (h.single i y disc))
  exact h.uniform (by positivity) (fun _ hx => h.terminal hy hi hx) disc

theorem frame12 (hp : p.σ = 5) (hl : 0 ≤ θ) (hr : θ ≤ 3.355) (k : Fin 32)
    {w : Fin 8 → ℝ} (hv : Short w) (ha : a ∈ Icc (0:ℝ) 1) :
    Frame p (shortTrial k θ w) θ a := by
  have H := short_ends θ
  exact frame hp (short_grid hl hr k hv.cap) (sharpEnvelope12 hl hr k hv)
    (ranges12 hl hr k hv) ha (L:=44) H.1 H.2 (by norm_num)
    (by rw [abs_of_nonneg hl];linarith only [hr])

theorem frameWide (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.12)
    {w : Fin 11 → ℝ} (hv : Long w) (ha : a ∈ Icc (0:ℝ) 1) :
    Frame p (wideTrial θ w) (θ-phase) a := by
  have H := wide_ends θ
  exact frame hp (wide_grid hθ hv.cap) (sharpEnvelopeWide hθ hv) (rangesWide hθ hv) ha
    (L:=49.4) H.1 H.2 (by norm_num) (by linarith only [hθ])

theorem frameLocal (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002)
    {w : Fin 11 → ℝ} (hv : Long w) (ha : a ∈ Icc (0:ℝ) 1) :
    Frame p (localTrial θ w) (θ-phase) a := by
  have H := actual_ends (Local13.argument θ)
  exact frame hp (local_grid hθ hv.cap) (sharpEnvelopeLocal hθ hv) (rangesLocal hθ hv) ha
    (L:=49.4) H.1 H.2 (by norm_num) (by linarith only [hθ])

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractBoundary
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath Phase.Ellipse.Motion
set_option maxRecDepth 32000
set_option maxHeartbeats 11500000
set_option Elab.async false
variable {m : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a x y z u t : ℝ}
    {i : Fin (m+1)}

theorem bell (hu : |u| ≤ 45.4) (ht : |t| ≤ 45.4) (hd : |u-t| ≤ 0.002) (y : ℝ) :
    gauss (y-u) ≤ Phase.Ellipse.damp y * gauss (y-t) := by
  have hs : |y-(u+t)/2| ≤ |y|+50 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_add_le u t,hu,ht]
  have he : (u-t)*(y-(u+t)/2) ≤ 0.002*(|y|+50) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hd hs (abs_nonneg _) (by norm_num)
  rw [gauss,gauss,Phase.Ellipse.damp,mul_left_comm (Real.exp _),←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [he])) norm_pos.le

theorem as_product (p : Parameters) (c : Cell) (a r y x : ℝ) :
    atom p c a r y x = gauss (y-RealCell c r a x)*dens p x := by
  rw [atom,V13.Flow.density,zed,mul_zero,add_zero,RealCell,sub_sub_eq_add_sub]

theorem Frame.compare (h : Frame p C r a)
    (hz : z ∈ Icc (left (C i) a) (right (C i) a))
    (hx : x ∈ Icc (left (C i) a) (right (C i) a)) (hd : |x-z| ≤ 0.01) (y : ℝ) :
    atom p (C i) a r y z ≤ 1.25*Phase.Ellipse.damp y * atom p (C i) a r y x := by
  have hs : dens p z ≤ 1.25 * dens p x := by
    rw [Envelope.source_id h.sigma,Envelope.source_id h.sigma]
    linarith only [Phase.Ellipse.peak_floor (h.source _ _ hz)
      (h.source _ _ hx) (hd.trans (by norm_num))]
  have hu := bell (h.bounds.support i a h.time z hz a h.time).1.le
    (h.bounds.support i a h.time x hx a h.time).1.le (by
      rw [RealCell,RealCell,sub_sub_sub_cancel_right]
      exact h.envelope.variation h.time hz hx ((abs_sub_comm _ _).trans_le hd)) y
  rw [as_product,as_product]
  have h₁ : 0 < gauss (y-RealCell (C i) r a z) := mul_pos norm_pos (Real.exp_pos _)
  exact (mul_le_mul hu hs (gaussianPDFReal_pos _ _ _ p.Vpos).le (h₁.le.trans hu)).trans_eq
    (by ring)

theorem Frame.sided (h : Frame p C r a)
    (hz : z = left (C i) a ∨ z = right (C i) a) (y : ℝ) (disc : Bool) :
    atom p (C i) a r y z ≤ 500*Phase.Ellipse.damp y * evidence p C a r y disc := by
  obtain ⟨hz',l,h₁,h₂,h₃⟩ := Phase.Ellipse.edge_slice
    (le_trans (by norm_num) (h.envelope.width_lower h.time i).le) hz
  have hd := Phase.Ellipse.damp_pos y
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.single i y disc)
    (mul_nonneg (by norm_num) hd.le))
  let f := atom p (C i) a r y
  have hpos (x) : 0 < f x := atom_pos .. 
  cases disc
  · have hr : ∀ x ∈ Icc l (l+0.01), f z / (1.25*Phase.Ellipse.damp y) ≤ f x := by
      intro x hx
      rw [div_le_iff₀ (by positivity),mul_comm]
      exact h.compare hz' ⟨h₁.trans hx.1,hx.2.trans h₂⟩ (h₃ x hx) y
    have hs := h.interval h₁ h₂ (by norm_num) (y:=y) hr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
    have he : 500*Phase.Ellipse.damp y*(0.01*(f z/(1.25*Phase.Ellipse.damp y))) =
        4*f z := by field_simp;ring
    rw [he]
    change f z ≤ _
    linarith only [hpos z]
  obtain ⟨hl,hr⟩ := terminal_nodes (h.ordered i) (h.envelope.width.moved h.time i).2
  have he : ∃ k : Fin 48,
      |mapped (left (C i) a) (right (C i) a) (ruleNode k)-z| ≤ 0.01 := by
    rcases hz with h₄ | h₄
    · refine ⟨0,abs_le.mpr ?_⟩
      constructor <;> linarith only [h₄,hl,(node_inside (h.ordered i) 0).1]
    refine ⟨47,abs_le.mpr ?_⟩
    constructor <;> linarith only [h₄,hr,(node_inside (h.ordered i) 47).2]
  obtain ⟨k,hk⟩ := he
  refine le_trans (h.compare hz' (node_inside (h.ordered i) k) hk y) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.taken k i y) (by positivity))
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hd]) (atom_pos ..).le

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractTilt
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000
set_option Elab.async false
variable {x y t u : ℝ}

theorem cosine (hx : |x| ≤ 1.328) : 0.239 < Real.cos x := by
  have he := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at he
  have h₀ : 0.996555 ≤ Real.cos (x/16) := by
    linarith only [he,Real.one_sub_sq_div_two_le_cos (x:=x/16)]
  have h₁ : 0.986243 ≤ Real.cos (x/8) := by
    rw [show x/8 = 2*(x/16) by ring,Real.cos_two_mul]
    linarith only [pow_le_pow_left₀ (by norm_num) h₀ 2]
  have h₂ : 0.945350 ≤ Real.cos (x/4) := by
    rw [show x/4 = 2*(x/8) by ring,Real.cos_two_mul]
    linarith only [pow_le_pow_left₀ (by norm_num) h₁ 2]
  have h₃ : 0.787373 ≤ Real.cos (x/2) := by
    rw [show x/2 = 2*(x/4) by ring,Real.cos_two_mul]
    linarith only [pow_le_pow_left₀ (by norm_num) h₂ 2]
  rw [show x = 2*(x/2) by ring,Real.cos_two_mul]
  linarith only [pow_le_pow_left₀ (by norm_num) h₃ 2]

def anchor (y : ℝ) := max (-40) (min y 40)
def adjust (y : ℝ) := Real.exp (-((y-anchor y)^2/2)-16*|y-anchor y|)

theorem anchor_bounded (y : ℝ) : |anchor y| ≤ 40 := by
  rw [anchor,abs_le]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem inward (hu : |u| ≤ 45.4) (h : 16 < |u-anchor y|) :
    (y-anchor y)*(u-anchor y) ≤ -16*|y-anchor y| := by
  rcases lt_trichotomy y (-40) with hy|hy|hy
  · have he : anchor y = -40 := max_eq_left ((min_le_left y _).trans hy.le)
    rw [he] at h ⊢
    rw [abs_of_nonpos (sub_nonpos.mpr hy.le)]
    have hd : 16 ≤ u- -40 := by
      rcases lt_abs.mp h with h₁|h₁
      · exact h₁.le
      linarith only [h₁,(abs_le.mp hu).1]
    linarith only [mul_le_mul_of_nonpos_left hd (sub_nonpos.mpr hy.le)]
  · subst y;norm_num [anchor]
  by_cases ha : y ≤ 40
  · rw [anchor,min_eq_left ha,max_eq_right hy.le,sub_self,zero_mul,abs_zero,mul_zero]
  have he : anchor y = 40 := by rw [anchor,min_eq_right (le_of_not_ge ha),max_eq_right (by norm_num)]
  rw [he] at h ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge ha))]
  have hd : u-40 ≤ -16 := by
    rcases lt_abs.mp h with h₁|h₁
    · linarith only [h₁,(abs_le.mp hu).2]
    linarith only [h₁]
  linarith only [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr (le_of_not_ge ha))]

theorem tilted (y u : ℝ) :
    gauss (y-u) = Real.exp (-((y-anchor y)^2/2)+(y-anchor y)*(u-anchor y))*gauss (anchor y-u) := by
  rw [gauss,gauss,mul_left_comm (Real.exp _),←Real.exp_add]
  congr 2
  ring

theorem project (hu : |u| ≤ 45.4) (ht : |t| ≤ 0.083) (y : ℝ) :
    0.23*gauss (y-u)+adjust y*(0.009*gauss (anchor y-u)-2*Real.exp (-128)) ≤
      Real.cos ((u-anchor y)*t)*gauss (y-u) := by
  have hp : 0 < adjust y := Real.exp_pos _
  have hn : 0 < gauss (y-u) := bell_positive _
  have hb : 0 < gauss (anchor y-u) := bell_positive _
  rcases le_or_gt |u-anchor y| 16 with h|h
  · have hc := cosine (x:=(u-anchor y)*t) (by
      rw [abs_mul]
      exact (mul_le_mul h ht (abs_nonneg _) (by norm_num)).trans (by norm_num))
    have hs : adjust y*gauss (anchor y-u) ≤ gauss (y-u) := by
      rw [tilted y u]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hb.le
      have hv := neg_le_abs ((y-anchor y)*(u-anchor y))
      rw [abs_mul] at hv
      linarith only [hv,mul_le_mul_of_nonneg_left h (abs_nonneg (y-anchor y))]
    linarith only [hs,mul_lt_mul_of_pos_right hc hn,mul_pos hp (Real.exp_pos (-128))]
  have hs : gauss (y-u) ≤ adjust y*gauss (anchor y-u) := by
    rw [tilted y u]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [inward hu h])) hb.le
  have he : gauss (anchor y-u) ≤ Real.exp (-128) := by
    have hi := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) h.le 2
    rw [sq_abs] at hi
    refine le_trans (mul_le_of_le_one_left (Real.exp_pos _).le
      (le_trans density_limit (by norm_num))) (Real.exp_le_exp.mpr ?_)
    linarith only [hi]
  linarith only [mul_le_mul_of_nonneg_left he hp.le,hs,
    mul_le_mul_of_nonneg_right (Real.neg_one_le_cos ((u-anchor y)*t)) hn.le,mul_pos hp hb]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractPhase
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath
set_option maxRecDepth 22000
set_option maxHeartbeats 11500000
set_option Elab.async false
variable {m : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a x u : ℝ}
    {z : ℂ} {i : Fin (m+1)}

def inflate (z : ℂ) := Real.exp (z.im^2/2)
def turn (z : ℂ) := Complex.exp (((z.re-anchor z.re)*z.im:ℝ)*Complex.I)
def kernel (p : Parameters) (c : Cell) (a r : ℝ) (z : ℂ) (x : ℝ) :=
  complexPhi (z-RealCell c r a x)*(dens p x:ℂ)

theorem turn_norm (z : ℂ) : ‖turn z‖ = 1 := by simp [turn,Complex.norm_exp]

theorem turned (z : ℂ) (u : ℝ) :
    (turn z * complexPhi (z-u)).re =
      inflate z * (Real.cos ((u-anchor z.re)*z.im)*gauss (z.re-u)) := by
  let A := (((z.re-anchor z.re)*z.im:ℝ):ℂ)*Complex.I - (z-u)^2/2
  have hr : A.re = z.im^2/2-((z.re-u)^2/2) := by
    unfold A
    rw [Complex.sub_re,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,
      pow_two,Complex.mul_re]
    simp
    ring
  have hi : A.im = (u-anchor z.re)*z.im := by
    unfold A
    rw [Complex.sub_im,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_im,
      pow_two,Complex.mul_im]
    simp
    ring
  rw [turn,complexPhi,mul_left_comm,←Complex.exp_add]
  change ((unitFactor:ℂ)*Complex.exp A).re = _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_re,hr,hi,Real.exp_sub,inflate,gauss,Real.exp_neg]
  ring

theorem kernel_norm (p : Parameters) (c : Cell) (a r : ℝ) (z : ℂ) (x : ℝ) :
    ‖kernel p c a r z x‖ = inflate z * atom p c a r z.re x := by
  have hp : 0 < dens p x := gaussianPDFReal_pos _ _ _ p.Vpos
  rw [kernel,norm_mul,exact_envelope,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.ofReal_re,
    inflate,as_product]
  ring

theorem kernel_real (p : Parameters) (c : Cell) (a r y x : ℝ) :
    kernel p c a r y x = (atom p c a r y x:ℂ) := by
  rw [kernel,as_product,←Complex.ofReal_sub,real_phi,Complex.ofReal_mul]

theorem kernel_cont (hp : p.σ = 5) (c : Cell) (a r : ℝ) (z : ℂ) :
    Continuous (kernel p c a r z) := by
  have hf := continuous_dens hp
  have hu := c.hu
  unfold kernel complexPhi RealCell val
  fun_prop

theorem density_le_one (hp : p.σ = 5) (x : ℝ) : dens p x ≤ 1 := by
  rw [dens_eq hp]
  refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)).trans ?_
  · linarith only [sq_nonneg x]
  linarith only [Gap.Lift.normal_high]

theorem Frame.projection (h : Frame p C r a) (hz : |z.im| ≤ 0.083)
    (hx : x ∈ Icc (left (C i) a) (right (C i) a)) :
    inflate z * (0.23*atom p (C i) a r z.re x + adjust z.re *
      (0.009*atom p (C i) a r (anchor z.re) x-2*Real.exp (-128))) ≤
    (turn z * kernel p (C i) a r z x).re := by
  have hd : 0 < dens p x := gaussianPDFReal_pos _ _ _ p.Vpos
  have hu := project (h.bounds.support i a h.time x hx a h.time).1.le hz z.re
  have he := mul_le_mul_of_nonneg_right hu hd.le
  have hm : 0 < adjust z.re*Real.exp (-128) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hn := mul_le_mul_of_nonneg_left (density_le_one h.sigma x) hm.le
  rw [kernel,←mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,turned,mul_assoc (inflate z),as_product,as_product]
  exact mul_le_mul_of_nonneg_left (by linarith only [he,hn]) (Real.exp_pos _).le

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

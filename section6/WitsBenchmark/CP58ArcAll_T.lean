/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP58WideCosts_T
public import WitsBenchmark.V14OuterE22ZJet
public import WitsBenchmark.V14OuterMove13

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.TrialCost
open Parameters V13.FixedPath
set_option maxHeartbeats 13000000
set_option maxRecDepth 32000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {L j u v dc ζ η δ M : ℝ} {T U : ℝ → ℝ}

def tolerance (u v η : ℝ) :=
  Real.sqrt (η^2+2.3*(5e-11)^2*Real.sqrt (u^2+v^2))

def score (p : Parameters) (L : ℝ) (U : ℝ → ℝ) :=
  Real.sqrt (∫ x, (gradient (p.source.restrict (Icc (-L) L)) id U 0 0.04 x)^2
    ∂p.source.restrict (Icc (-L) L))

/-- This test only concerns the trial U and the declared initial price j.
    The competing extension does not enter its norm or price. -/
def credit (p : Parameters) (L : ℝ) (U : ℝ → ℝ) (j u v dc ζ η : ℝ) :=
  let A := tolerance u v η
  let W := Real.sqrt (u^2+v^2)
  let G := max (score p L U-A) 0
  j+(0.020*u^2+0.063*v^2+G^2/0.032)-5.6*A*W-dc*ζ*W ≤
    fittedJ (p.source.restrict (Icc (-L) L)) 0.04 U

theorem cells_data {ι : Type} [Fintype ι] [Nonempty ι] {μ : Measure ℝ} {ν : ι → Measure ℝ}
    {B : ι → Window} (hμ : μ = ∑ i, ν i) (hν : ∀ i, ν i ≠ 0)
    (hu : Measurable U) (ht : Measurable T)
    (hh : ∀ i, ∀ᵐ x ∂ν i, (B i).fits (U x) (T x)) : ∃ M, Data μ U (T-U) M := by
  refine ⟨1+∑ i, (B i).size,?_,le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => Window.size_nonneg _),hu,ht.sub hu,?_⟩
  · intro he
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hf : ∀ᵐ _ ∂μ, False := by rw [he];simp
    rw [hμ,←Measure.sum_fintype,Measure.ae_sum_iff] at hf
    have hn : NeZero (ν i) := ⟨hν i⟩
    exact (hf i).exists.choose_spec
  rw [hμ,←Measure.sum_fintype,Measure.ae_sum_iff]
  intro i
  have hb : (B i).size ≤ 1 + ∑ j, (B j).size := by
    apply le_trans (Finset.single_le_sum (f:=fun j => (B j).size)
      (fun _ _ => Window.size_nonneg _) (Finset.mem_univ i))
    exact le_add_of_nonneg_left zero_le_one
  filter_upwards [hh i] with x hx
  exact ⟨(Window.bounded hx).1.trans hb,(Window.bounded hx).2.trans hb⟩

theorem signal_admissible
    (h : Data (p.source.restrict (Icc (-L) L)) U (T-U) M) :
    Admissible (p.source.restrict (Icc (-L) L)) T
      (Gaussian.post ((p.source.restrict (Icc (-L) L)).map T)) := by
  let μ := p.source.restrict (Icc (-L) L)
  have he : T = current U (T-U) 1 := by
    rw [←along_eq]
    funext x
    simp [along]
  have ht : Measurable T := by
    rw [he]
    exact h.first.add (measurable_const.mul h.second)
  have hpc (r : ℝ) : Gaussian.post (μ.map (current U (T-U) r)) = V13.FixedPath.post μ U (T-U) r := by
    have hs : Measurable (current U (T-U) r) := h.first.add (measurable_const.mul h.second)
    funext y
    rw [conditional_expectation hs]
    simp only [V13.FixedPath.post,V13.FixedPath.mass,avg,factor,bell,sub_zero,current]
  have hp := (congrArg (fun F => Gaussian.post (μ.map F)) he).trans (hpc 1)
  obtain ⟨R,_,_,hu⟩ := V13.FixedPath.radius h 1
  specialize hu 1 (Metric.mem_ball_self zero_lt_one)
  have hb : ∀ᵐ x ∂μ, |T x| ≤ R :=
    (data_ae h).mono fun x hx => (congrArg abs (congrFun he x)).le.trans (hu _ hx)
  change Admissible μ T (Gaussian.post (μ.map T))
  rw [hp]
  have hm := (observation_cont h 1).2.1.measurable
  refine ⟨ht,hm,?_,finite_estimation ht hm hb (mean_bound h hu)⟩
  refine (integrable_const ((R+L)^2)).mono' ((ht.sub measurable_id).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hb,ae_restrict_mem measurableSet_Icc] with x hx hy
  change ‖(T x-x)^2‖ ≤ (R+L)^2
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hx (abs_le.mpr hy))) 2

theorem score_direction (hl : 0 ≤ L) (h : Data (p.source.restrict (Icc (-L) L)) U (T-U) M) :
    -2*Debit.norm p L U T*score p L U ≤ deriv (path p L U T) 0 := by
  let μ := p.source.restrict (Icc (-L) L)
  have hh : ∀ᵐ x ∂μ, |x| ≤ L := (ae_restrict_mem measurableSet_Icc).mono fun _ hx => abs_le.mpr hx
  have hg : gradient μ id U (T-U) 0.04 = gradient μ id U 0 0.04 := by
    funext x
    have hp : V13.FixedPath.post μ U (T-U) 0 = V13.FixedPath.post μ U 0 0 := by
      funext y
      simp only [V13.FixedPath.post,V13.FixedPath.mass,avg,V13.FixedPath.position,V13.FixedPath.factor,
        V13.FixedPath.bell,atTime,zero_mul,add_zero]
    rw [gradient,gradient,hp]
  have hd := directional_bound h (effort_data h hl hh) 0.04
    (show 0 ≤ Debit.norm p L U T from Real.sqrt_nonneg _) (norm_sq p L U T)
  rw [hg,←along_cost h] at hd
  exact hd

theorem lift_test (hl : 0 ≤ L) (h : Data (p.source.restrict (Icc (-L) L)) U (T-U) M)
    (hc : credit p L U j u v dc ζ η) :
    ∃ A, A^2 = η^2+2.3*(5e-11)^2*Real.sqrt (u^2+v^2) ∧
      Gram p L U T j u v (Real.sqrt (u^2+v^2)) A dc ζ := by
  let A := tolerance u v η
  let g := max (score p L U-A) 0
  refine ⟨A,Real.sq_sqrt (by positivity),⟨0.020*u^2+0.063*v^2+g^2/0.032,g^2,g,le_rfl,?_,?_,?_⟩⟩
  · rw [show (0.04:ℝ)-0.008=0.032 by norm_num,add_sub_cancel_right]
  · rw [path,show along U T 0 = U by funext x; simp [along]]
    exact hc
  have hg : score p L U-A ≤ g := le_max_left _ _
  have hn : 0 ≤ Debit.norm p L U T := Real.sqrt_nonneg _
  refine le_trans ?_ (score_direction hl h)
  linarith only [mul_le_mul_of_nonneg_right hg hn]

theorem costs (hl : 0 ≤ L) (h : Data (p.source.restrict (Icc (-L) L)) U (T-U) M)
    (hc : credit p L U j u v dc ζ η)
    (hv : fittedJ (p.source.restrict (Icc (-L) L)) 0.04 T ≤ p.optimum+δ) :
    Costs p L U T j u v dc ζ η δ :=
  ⟨lift_test hl h hc,_,signal_admissible h,hv⟩

end Wits.Gaussian.V14.Outer.Debit.TrialCost
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Rows
open Parameters V13.FixedPath Debit Debit.TrialCost
set_option maxHeartbeats 10000000
set_option maxRecDepth 26000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {θ t j u v δ : ℝ} {T : ℝ → ℝ}

namespace Thirteen
variable {a c : Cut → ℝ} {P : Cell → Polynomial}

theorem eligible_data (hp : p.σ = 5) (hf : Family P t a) (hc : Moved c a)
    (hs : Eligible p c (centers P t) T) :
    ∃ M, Data (p.source.restrict (Icc (-49.4) 49.4)) (piecewise P t a c) (T-piecewise P t a c) M := by
  obtain ⟨ht,hm,q,w,hq,hw⟩ := hs
  have hd := hf.cuts c hc
  obtain ⟨l,h,hr⟩ := rays hp hd q w hq hw ht hm
  refine cells_data (ν:=laws p c) (B:=interval P t a c l h)
    (split_closed p c (fun i => by linarith only [cell_length hd i]) hc.1 hc.2.1)
    (positive hp hd) (trial_measurable _ _ _ _) ht ?_
  intro i
  have hx : ∀ᵐ x ∂laws p c i, x ∈ Ioc (c i.castSucc) (c i.succ) :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [hx,hr.range i] with x he hv
  refine ⟨⟨?_,?_⟩,hv⟩
  · change centers P t i + shift c a i - 0.17 ≤ piecewise P t a c x
    linarith only [(abs_lt.mp (trial_fit hf hc he)).1]
  change piecewise P t a c x ≤ centers P t i + shift c a i + 0.17
  linarith only [(abs_lt.mp (trial_fit hf hc he)).2]

theorem wide_costs (hp : p.σ = 5) (hθ : |θ-3.29462462351828166| ≤ 0.12)
    (hc : Moved c (fun i => Wide13.location i (Wide13.argument θ)))
    (hs : Eligible p c (centers Wide13.cells (Wide13.argument θ)) T)
    (hi : credit p 49.4 (piecewise Wide13.cells (Wide13.argument θ)
      (fun i => Wide13.location i (Wide13.argument θ)) c) j u v 1.5 3e-12 3e-12)
    (hv : fittedJ (p.source.restrict (Icc (-49.4) 49.4)) 0.04 T ≤ p.optimum+δ) :
    Costs p 49.4 (piecewise Wide13.cells (Wide13.argument θ)
      (fun i => Wide13.location i (Wide13.argument θ)) c) T j u v 1.5 3e-12 3e-12 δ := by
  have hx : |Wide13.argument θ| ≤ 0.75 := by
    change |(θ-3.29462462351828166)/0.16| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
    linarith only [hθ]
  obtain ⟨_,h⟩ := eligible_data hp (Wide13.family hx) hc hs
  exact costs (by norm_num) h hi hv

end Thirteen

namespace Twelve
variable {c : Cut → ℝ}

theorem eligible_data (hθ : 0 ≤ θ) (he : θ ≤ 3.356)
    (hc : Moved c (2*θ/3.29462462351828166-1))
    (hs : Eligible p c (2*θ/3.29462462351828166-1) T) (n : Panel) :
    let U := piecewise n c (2*θ/3.29462462351828166-1)
    ∃ M, Data (p.source.restrict (Icc (-44) 44)) U (T-U) M := by
  let x := 2*θ/3.29462462351828166-1
  obtain ⟨f,s,_,hr,ht⟩ := regions x
  have hx := phase_ellipse hθ he
  have hd := actual_cuts hx ht hc hr
  obtain ⟨hT,hm,q,w,hq,hw⟩ := hs
  obtain ⟨l,h,hg⟩ := rays hx hc q w hq hw hT hm
  refine cells_data (ν:=laws p c) (B:=interval n c x l h)
    (split_closed p c (fun i => (hd.sep i).le) hc.1 hc.2.1)
    (positive hd p) (trial_measurable _ _ _) hT ?_
  intro i
  have hz : ∀ᵐ z ∂laws p c i, z ∈ Ioc (c i.castSucc) (c i.succ) :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [hz,hg.range i] with z hy hu
  refine ⟨?_,hu⟩
  have hi : |localPoly x i z-Arc.value i x| < envelope i := radius_fit hθ he hc hy
  simp only [interval,piecewise_eq hd hy]
  dsimp only [x] at hi ⊢
  constructor <;> linarith only [(abs_lt.mp hi).1,(abs_lt.mp hi).2]

theorem arc_costs (hθ : 0 ≤ θ) (he : θ ≤ 3.356)
    (hc : Moved c (2*θ/3.29462462351828166-1))
    (hs : Eligible p c (2*θ/3.29462462351828166-1) T) (n : Panel)
    (hi : credit p 44 (piecewise n c (2*θ/3.29462462351828166-1)) j u v 1.35 1e-11 1e-12)
    (hv : fittedJ (p.source.restrict (Icc (-44) 44)) 0.04 T ≤ p.optimum+δ) :
    Costs p 44 (piecewise n c (2*θ/3.29462462351828166-1)) T j u v 1.35 1e-11 1e-12 δ := by
  obtain ⟨_,h⟩ := eligible_data hθ he hc hs n
  exact costs (by norm_num) h hi hv
end Twelve

end Wits.Gaussian.V14.Outer.Rows
end


open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {v : Fin 14 → ℝ}

/-- No auxiliary receiver, price parameters, or mixed derivative bounds
    are part of this test. The first inequality is independent of S. -/
structure WideTrial (θ : ℝ) (v : Fin 14 → ℝ) : Prop where
  preliminary : |θ-pinned| ≤ 0.12
  trial : ∃ (c : Fin 14 → ℝ) (S : ℝ → ℝ),
    Fill.WideLift.sharedInterior c v ∧ Moved c (Fill.WideLift.refcut θ) ∧
    Eligible classical c (centers Outer.Wide13.cells (Outer.Wide13.argument θ)) S ∧
    TrialCost.credit classical 49.4 (Fill.WideLift.signal θ c)
      (classical.optimum-4.324e-23+1e-7*(θ-pinned)^2)
      (Fill.WideLift.part classical θ c false) (Fill.WideLift.part classical θ c true)
      1.5 3e-12 3e-12 ∧
    Outer.fittedJ (classical.source.restrict (Icc (-49.4) 49.4)) 0.04 S ≤
      classical.optimum + 2*Fill.wide classical

theorem WideTrial.setup (h : WideTrial θ v) : WideSetup θ v := by
  obtain ⟨c,S,hd,hc,hs,hi,hv⟩ := h.trial
  exact ⟨h.preliminary,c,classical.optimum,_,S,hd,hc,le_rfl,le_rfl,hs,
    wide_costs (p:=classical) (θ:=θ) rfl h.preliminary hc hs hi hv⟩


end Wits.Gaussian.V14.InnerPaper.Near
end



section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill.Align
variable {C D : List ℤ} {θ : ℝ}

def difference (A B : Jet) : ℤ :=
  (A.slope*200000000000000000)*16 - (B.slope*100)*329462462351828166

def fits (C D : List ℤ) : Prop :=
  let A := summary 1 0 C
  let B := summary 0 0 D
  13^2*A.err ≤ 7*scale ∧ 132^2*B.err ≤ 7*scale ∧
  1000000*(A.val-B.val).natAbs ≤ 2*scale ∧
  100000*(difference A B).natAbs ≤ 2*scale*16*329462462351828166

instance (C D : List ℤ) : Decidable (fits C D) := by unfold fits;infer_instance

theorem jet_difference {A B : Jet}
    (hv : 1000000*(A.val-B.val).natAbs ≤ 2*scale)
    (hd : 100000*(difference A B).natAbs ≤ 2*scale*16*329462462351828166)
    (hθ : |θ-phase| ≤ 0.021) :
    |A.line (Arc.argument θ-1)-B.line (Wide13.argument θ-0)| ≤ 3e-6*scale := by
  have hh := (Nat.cast_le (α:=ℝ)).mpr hv
  have he := (Nat.cast_le (α:=ℝ)).mpr hd
  unfold difference at he
  rw [Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs] at hh he
  push_cast at hh he
  let m : ℝ := (A.slope:ℝ)*200000000000000000*16 - (B.slope:ℝ)*100*329462462351828166
  have h₀ : |(A.val:ℝ)-B.val| ≤ 2e-6*scale := by linarith only [hh]
  have h₁ : |m| ≤ 2e-5*scale*16*329462462351828166 := by unfold m;linarith only [he]
  have h₂ := mul_le_mul hθ h₁ (abs_nonneg _) (by norm_num)
  have h₃ : |(θ-phase)*m/(16*329462462351828166)| ≤ 1e-6*scale := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<16*329462462351828166),
      div_le_iff₀ (by norm_num)]
    linarith only [h₂,Nat.cast_nonneg scale (α:=ℝ)]
  have h₄ : A.line (Arc.argument θ-1)-B.line (Wide13.argument θ-0) =
      ((A.val:ℝ)-B.val)+(θ-phase)*m/(16*329462462351828166) := by
    unfold Jet.line Arc.argument Wide13.argument phase m
    ring
  rw [h₄]
  exact (abs_add_le _ _).trans (by linarith only [h₀,h₃])

theorem match_curve (hθ : |θ-phase| ≤ 0.021) (hc : fits C D) :
    |curve C (Arc.argument θ)-curve D (Wide13.argument θ)| < 0.00002 := by
  have hA : |Arc.argument θ-(1:ℤ)| ≤ (13:ℕ)/(1000:ℝ) := by
    rw [show Arc.argument θ-(1:ℤ) = (θ-phase)*2/3.29462462351828166 by
      unfold Arc.argument phase;push_cast;ring,abs_div,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<3.29462462351828166),
      div_le_iff₀ (by norm_num)]
    push_cast
    linarith only [hθ]
  have hB : |Wide13.argument θ-(0:ℤ)| ≤ (132:ℕ)/(1000:ℝ) := by
    change |(θ-phase)/0.16-(0:ℤ)| ≤ _
    rw [Int.cast_zero,sub_zero,abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.16),
      div_le_iff₀ (by norm_num)]
    push_cast
    linarith only [hθ]
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hc
  have hu := sum_abs (C:=C) (by push_cast at hA;rw [abs_le];constructor <;>
    linarith only [(abs_le.mp hA).1,(abs_le.mp hA).2]) hA h₀
  have hv := sum_abs (C:=D) (by push_cast at hB;rw [abs_le];constructor <;>
    linarith only [(abs_le.mp hB).1,(abs_le.mp hB).2]) hB h₁
  have hw := jet_difference h₂ h₃ hθ
  push_cast at hu hv
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  apply (mul_lt_mul_iff_of_pos_left hs).mp
  rw [←abs_of_pos hs,←abs_mul,abs_of_pos hs,mul_sub,abs_lt]
  constructor <;> linarith only [hs,(abs_le.mp hu).1,(abs_le.mp hu).2,(abs_le.mp hv).1,
    (abs_le.mp hv).2,(abs_le.mp hw).1,(abs_le.mp hw).2]

def oldCut (i : Fin 10) : Fin 13 := ⟨i.val+1,by omega⟩
def newCut (i : Fin 10) : Fin 14 := ⟨i.val+2,by omega⟩
def oldCell (i : Fin 8) : Fin 12 := ⟨i.val+2,by omega⟩
def newCell (i : Fin 8) : Fin 13 := ⟨i.val+3,by omega⟩

theorem moved_cuts (hθ : |θ-phase| ≤ 0.021) (i : Fin 10) :
    |Arc.location (oldCut i) (Arc.argument θ) -
      Wide13.location (newCut i) (Wide13.argument θ)| < 0.00002 := by
  have h : ∀ i, fits (Arc.cuts (oldCut i)) (Wide13.cuts (newCut i)) := by decide +kernel
  exact match_curve hθ (h i)

theorem moved_cells (hθ : |θ-phase| ≤ 0.021) (i : Fin 8) :
    |Arc.value (oldCell i) (Arc.argument θ) -
      Wide13.value (newCell i) (Wide13.argument θ)| < 0.0001 := by
  have h : ∀ i, fits (Arc.constant (oldCell i)) (Wide13.constant (newCell i)) := by decide +kernel
  exact (match_curve hθ (h i)).trans (by norm_num)
end Debit.Fill.Align

end Wits.Gaussian.V14.Outer

end
end

section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill.Align
open Parameters Central
variable {p : Parameters} {θ u v w : ℝ} {c : Fin 14 → ℝ}

theorem pinned (θ : ℝ) : Arc.location 6 (Arc.argument θ) = θ ∧
    Wide13.location 7 (Wide13.argument θ) = θ := by
  have ha : Arc.cuts 6 = [1317849849407312664000,1317849849407312664000,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by decide +kernel
  have hw : Wide13.cuts 7 = [2635699698814625328000,128000000000000000000,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by decide +kernel
  unfold Arc.location Wide13.location
  rw [ha,hw]
  simp only [curve,evaluate,ordinate,Int.cast_zero,zero_div,mul_zero,add_zero]
  norm_num [Arc.argument,Wide13.argument,scale,cheb]
  ring

def wideCut (i : Fin 8) : Fin 14 := ⟨i.val+3,by omega⟩
def fee (i : Fin 8) : ℝ := if i=0 ∨ i=7 then 0.070 else 0.004

def arcItems (p : Parameters) (θ : ℝ) (c : Fin 14 → ℝ) (u v w : ℝ) :=
  ∀ i, 0.017*dens p (Arc.location (slot i) (Arc.argument θ))*
    (c (wideCut i)-Arc.location (slot i) (Arc.argument θ))^2 ≤ Switches.energy u v w

theorem arc_displacements (hp : p.σ = 5) (he : θ ≤ 3.356) (hθ : |θ-phase| ≤ 0.12)
    (hf : arcItems p θ c u v w) (hb : Switches.energy u v w < 2.125e-11)
    (i : Fin 8) :
    |c (wideCut i)-Arc.location (slot i) (Arc.argument θ)| < fee i := by
  have hx := arc_weights hθ he i
  unfold fee
  split <;> rename_i h
  · rw [if_pos h] at hx
    exact move2432 hp hx.le (hf i) hb
  rw [if_neg h] at hx
  exact move171 hp hx.le (hf i) hb

structure Changed (c : Fin 14 → ℝ) (θ : ℝ) : Prop where
  first : c 0 = -49.4
  last : c 13 = 49.4
  low : c 1 = Wide13.location 1 (Wide13.argument θ)
  high : c 12 = Wide13.location 12 (Wide13.argument θ)
  left : |c 2-Arc.location 1 (Arc.argument θ)| < 0.280
  right : |c 11-Arc.location 10 (Arc.argument θ)| < 0.303
  pin : c 7 = θ
  middle : ∀ i, |c (wideCut i)-Arc.location (slot i) (Arc.argument θ)| < fee i

theorem Changed.central (s : Changed c θ) (hθ : |θ-phase| ≤ 0.021) (i : Fin 8) :
    |c (wideCut i)-Wide13.location (wideCut i) (Wide13.argument θ)| < fee i+0.00002 := by
  have hh : |Arc.location (slot i) (Arc.argument θ) -
      Wide13.location (wideCut i) (Wide13.argument θ)| < 0.00002 :=
    moved_cuts hθ ⟨i.val+1,by omega⟩
  exact (abs_sub_le _ _ _).trans_lt (add_lt_add (s.middle i) hh)

theorem Changed.side (s : Changed c θ) (hθ : |θ-phase| ≤ 0.021) :
    |c 2-Wide13.location 2 (Wide13.argument θ)| < 0.28002 ∧
    |c 11-Wide13.location 11 (Wide13.argument θ)| < 0.30302 := by
  have hl : |Arc.location 1 (Arc.argument θ)-Wide13.location 2 (Wide13.argument θ)| < 0.00002 :=
    moved_cuts hθ 0
  have hr : |Arc.location 10 (Arc.argument θ)-Wide13.location 11 (Wide13.argument θ)| < 0.00002 :=
    moved_cuts hθ 9
  exact ⟨(abs_sub_le _ _ _).trans_lt ((add_lt_add s.left hl).trans_eq (by norm_num)),
    (abs_sub_le _ _ _).trans_lt ((add_lt_add s.right hr).trans_eq (by norm_num))⟩

theorem Changed.moved (s : Changed c θ) (hθ : |θ-phase| ≤ 0.021) :
    Rows.Thirteen.Moved c (fun i => Wide13.location i (Wide13.argument θ)) := by
  refine ⟨s.first,s.last,?_⟩
  have hm (i : Fin 8) : |c (wideCut i)-Wide13.location (wideCut i) (Wide13.argument θ)| ≤
      0.16 := by
    apply (s.central hθ i).le.trans
    unfold fee
    split <;> norm_num
  have h₀ : Wide13.location 0 (Wide13.argument θ) = -49.4 := by
    have hc : Wide13.cuts 0 = [-39520000000000000000000,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by decide +kernel
    rw [Wide13.location,hc]
    simp only [curve,evaluate,ordinate,Int.cast_zero,zero_div,mul_zero,add_zero]
    norm_num [scale,cheb]
  have h₁ : Wide13.location 13 (Wide13.argument θ) = 49.4 := by
    have hc : Wide13.cuts 13 = [39520000000000000000000,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by decide +kernel
    rw [Wide13.location,hc]
    simp only [curve,evaluate,ordinate,Int.cast_zero,zero_div,mul_zero,add_zero]
    norm_num [scale,cheb]
  intro i
  fin_cases i
  · change |c 0-Wide13.location 0 _| ≤ _
    rw [s.first,h₀]
    norm_num [Rows.coord,Rows.Thirteen.displacement]
  · change |c 1-Wide13.location 1 _| ≤ _
    rw [s.low]
    norm_num [Rows.coord,Rows.Thirteen.displacement]
  · exact (s.side hθ).1.le.trans (by norm_num [Rows.coord,Rows.Thirteen.displacement])
  · exact (hm 0).trans (by norm_num [Rows.coord,Rows.Thirteen.displacement])
  · exact (hm 1).trans (by norm_num [Rows.coord,Rows.Thirteen.displacement])
  · exact (hm 2).trans (by norm_num [Rows.coord,Rows.Thirteen.displacement])
  · exact (hm 3).trans (by norm_num [Rows.coord,Rows.Thirteen.displacement])
  · change |c 7-Wide13.location 7 _| ≤ _
    rw [s.pin,(pinned θ).2]
    norm_num [Rows.coord,Rows.Thirteen.displacement]
  · exact (hm 5).trans (by norm_num [Rows.coord,Rows.Thirteen.displacement])
  · exact (hm 6).trans (by norm_num [Rows.coord,Rows.Thirteen.displacement])
  · exact (hm 7).trans (by norm_num [Rows.coord,Rows.Thirteen.displacement])
  · exact (s.side hθ).2.le.trans (by norm_num [Rows.coord,Rows.Thirteen.displacement])
  · change |c 12-Wide13.location 12 _| ≤ _
    rw [s.high]
    norm_num [Rows.coord,Rows.Thirteen.displacement]
  change |c 13-Wide13.location 13 _| ≤ _
  rw [s.last,h₁]
  norm_num [Rows.coord,Rows.Thirteen.displacement]
end Debit.Fill.Align

end Wits.Gaussian.V14.Outer

end
end

section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill.Align
open Central Parameters Rows Rows.Twelve
variable {p : Parameters} {θ w : ℝ} {c : Fin 14 → ℝ} {d : Cut → ℝ}

def outermost (j : Shift) := j=0 || j=7
def term12 (p : Parameters) (θ : ℝ) (d : Cut → ℝ) (j : Shift) :=
  dens p (Arc.location (free j) (Arc.argument θ))*
    (d (free j)-Arc.location (free j) (Arc.argument θ))^2
def portion (p : Parameters) (θ : ℝ) (d : Cut → ℝ) (side : Bool) :=
  Real.sqrt (∑ j : Shift, if outermost j = side then term12 p θ d j else 0)

theorem divided12 (p : Parameters) (θ : ℝ) (d : Cut → ℝ) :
    (portion p θ d false)^2+(portion p θ d true)^2 = ∑ j, term12 p θ d j := by
  have ht (q : Bool) : 0 ≤ (∑ i : Shift, if outermost i = q then term12 p θ d i else 0) := by
    apply Finset.sum_nonneg
    intro i _
    split
    · exact mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)
    exact le_rfl
  rw [portion,portion,Real.sq_sqrt (ht false),Real.sq_sqrt (ht true),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases hh : outermost j <;> simp

theorem single12 (p : Parameters) (θ : ℝ) (d : Cut → ℝ) (w : ℝ) (j : Shift) :
    0.017*dens p (Arc.location (free j) (Arc.argument θ))*
      (d (free j)-Arc.location (free j) (Arc.argument θ))^2 ≤
      Switches.energy (portion p θ d false) (portion p θ d true) w := by
  have hm : term12 p θ d j ≤ ∑ i, term12 p θ d i :=
    Finset.single_le_sum (f:=term12 p θ d)
      (fun _ _ => mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)) (Finset.mem_univ j)
  rw [←divided12] at hm
  unfold Switches.energy
  unfold term12 at hm
  linarith only [hm,sq_nonneg (portion p θ d true),sq_nonneg w]

theorem centered12 (hh : ∀ i, c (wideCut i) = d (slot i)) (hpin : c 7 = θ) (p : Parameters)
    (w : ℝ) : arcItems p θ c (portion p θ d false) (portion p θ d true) w := by
  intro i
  have h₀ := hh i
  fin_cases i
  · rw [h₀];exact single12 p θ d w 0
  · rw [h₀];exact single12 p θ d w 1
  · rw [h₀];exact single12 p θ d w 2
  · rw [h₀];exact single12 p θ d w 3
  · change 0.017*dens p (Arc.location 6 (Arc.argument θ))*
      (c 7-Arc.location 6 (Arc.argument θ))^2 ≤ _
    rw [hpin,(pinned θ).1,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]
    unfold Switches.energy
    positivity
  · rw [h₀];exact single12 p θ d w 4
  · rw [h₀];exact single12 p θ d w 5
  rw [h₀];exact single12 p θ d w 6

structure Capture (c : Fin 14 → ℝ) (θ : ℝ) : Prop where
  first : c 0 = -49.4
  last : c 13 = 49.4
  low : c 1 = Wide13.location 1 (Wide13.argument θ)
  high : c 12 = Wide13.location 12 (Wide13.argument θ)
  pin : c 7 = θ
  left : |θ-phase| ≤ 0.023 → |c 3-Arc.location 2 (Arc.argument θ)| ≤ 0.070 →
    |c 2-Arc.location 1 (Arc.argument θ)| < 0.280
  right : |θ-phase| ≤ 0.023 → |c 10-Arc.location 9 (Arc.argument θ)| ≤ 0.090 →
    |c 11-Arc.location 10 (Arc.argument θ)| < 0.303

theorem Capture.changed (s : Capture c θ) (hp : p.σ = 5)
    (hc : ∀ i, c (wideCut i) = d (slot i)) (hθ : |θ-phase| ≤ 0.021) (he : θ ≤ 3.356)
    (h : Switches.energy (portion p θ d false) (portion p θ d true) w < 2.125e-11) :
    Changed c θ := by
  have hm := arc_displacements hp he (hθ.trans (by norm_num)) (centered12 hc s.pin p w) h
  exact ⟨s.first,s.last,s.low,s.high,s.left (hθ.trans (by norm_num))
    ((hm 0).le.trans (by norm_num [fee])),s.right (hθ.trans (by norm_num))
    ((hm 7).le.trans (by norm_num [fee])),s.pin,hm⟩
end Debit.Fill.Align

end Wits.Gaussian.V14.Outer

end
end


-- WarmAlignment.lean
section
/-! A tighter use of the twelve-cell energy allows the ordinary narrow
rank read to control both fifth cuts, including the negative ray. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 34000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q u v w : ℝ} {c d : Fin 14 → ℝ}

theorem first_index {k n : ℕ} {xs : List Outer.Ranking.Entry} {r : Outer.Ranking.Entry}
    (h : Outer.Ranking.checked k n xs = true) (hr : r ∈ xs) : k ≤ r.index := by
  induction xs generalizing k with
  | nil => simp at hr
  | cons e es ih =>
    simp only [Outer.Ranking.checked,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases List.mem_cons.mp hr with rfl|he
    · exact h.1.1.1.ge
    have hi := ih h.2 he
    omega

def nearestTest (r : Outer.Ranking.Entry) : Bool :=
  decide (r.index ≤ 266 ∨ r.lh ≤ Outer.Ranking.Den*6696000 ∨ r.lh < Outer.Ranking.Den*(r.index*25000))




theorem outward_jumps (ht : T ∈ classical.canonical) (hθ : oriented T θ) (s : Bool) :
    fourth s (grid ht θ) ∈ jumps (sideLaw s T) ∧
    previous s (grid ht θ) ∈ jumps (sideLaw s T) ∧
    Outer.Debit.position s (grid ht θ) ∈ jumps (sideLaw s T) := by
  cases s
  · obtain ⟨hv,he⟩ := side_valid ht false
    have hj (i : Fin 14) (h₀ : 0 < i.val) (h₁ : i.val < 13) :
        -grid ht θ i ∈ jumps (sideLaw false T) := by
      rw [jump_reflect ht hv he,neg_neg]
      exact grid_jump ht hθ i h₀ h₁
    exact ⟨hj 3 (by decide) (by decide),hj 2 (by decide) (by decide),hj 1 (by decide) (by decide)⟩
  exact ⟨grid_jump ht hθ 10 (by decide) (by decide),grid_jump ht hθ 11 (by decide) (by decide),
    grid_jump ht hθ 12 (by decide) (by decide)⟩

theorem before_fourth (ht : T ∈ classical.canonical) (ho : oriented T θ) (s : Bool) :
    ∃ b ∈ jumps (sideLaw s T), Next (sideLaw s T) b (fourth s (grid ht θ)) := by
  cases s
  · obtain ⟨hv,he⟩ := side_valid ht false
    refine ⟨-grid ht θ 4,?_,next_reflected ht (consecutive ht θ 3 (by decide) (by decide))⟩
    rw [jump_reflect ht hv he,neg_neg]
    exact grid_jump ht ho 4 (by decide) (by decide)
  exact ⟨grid ht θ 9,grid_jump ht ho 9 (by decide) (by decide),
    consecutive ht θ 9 (by decide) (by decide)⟩

def template (θ : ℝ) (c : Fin 14 → ℝ) (j : Fin 14) :=
  if j=1 ∨ j=12 then Fill.WideLift.refcut θ j else c j

theorem template_shared (θ : ℝ) (c : Fin 14 → ℝ) : ∀ j : Fin 14, j ≠ 1 → j ≠ 12 → c j = template θ c j :=
  fun _ hl hr => (if_neg (not_or.mpr ⟨hl,hr⟩)).symm

def priorFourth (s : Bool) (θ : ℝ) :=
  if s then Outer.Arc.location 9 (Outer.Arc.argument θ)
  else -Outer.Arc.location 2 (Outer.Arc.argument θ)
def priorFifth (s : Bool) (θ : ℝ) :=
  if s then Outer.Arc.location 10 (Outer.Arc.argument θ)
  else -Outer.Arc.location 1 (Outer.Arc.argument θ)

theorem prior_range (hθ : |θ-phase| ≤ 0.021) (s : Bool) :
    priorFourth s θ ∈ Ioo (24.13:ℝ) 24.21 ∧
    priorFifth s θ-priorFourth s θ ∈ Ioo (7.79:ℝ) 7.82 := by
  cases s
  · have hx := Fill.wide_between (m:=-242000) (n:=-241400) (C:=Outer.Wide13.cuts 3)
      hθ (by decide +kernel)
    have hy := Fill.wide_between (m:=78000) (n:=78100)
      (C:=Outer.minus (Outer.Wide13.cuts 3) (Outer.Wide13.cuts 2)) hθ (by decide +kernel)
    rw [Outer.curve_minus] at hy
    push_cast at hx hy
    have hh : |Outer.Arc.location 2 (Outer.Arc.argument θ) -
        Outer.curve (Outer.Wide13.cuts 3) (Outer.Wide13.argument θ)| < 0.00002 :=
      Fill.Align.moved_cuts hθ 1
    have hk : |Outer.Arc.location 1 (Outer.Arc.argument θ) -
        Outer.curve (Outer.Wide13.cuts 2) (Outer.Wide13.argument θ)| < 0.00002 :=
      Fill.Align.moved_cuts hθ 0
    rw [abs_lt] at hh hk
    simp only [priorFourth,priorFifth,Bool.false_eq_true,if_false]
    constructor <;> constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hh.1,hh.2,hk.1,hk.2]
  have hx := Fill.wide_between (m:=241400) (n:=242000) (C:=Outer.Wide13.cuts 10)
    hθ (by decide +kernel)
  have hy := Fill.wide_between (m:=78000) (n:=78100)
    (C:=Outer.minus (Outer.Wide13.cuts 11) (Outer.Wide13.cuts 10)) hθ (by decide +kernel)
  rw [Outer.curve_minus] at hy
  push_cast at hx hy
  have hh : |Outer.Arc.location 9 (Outer.Arc.argument θ) -
      Outer.curve (Outer.Wide13.cuts 10) (Outer.Wide13.argument θ)| < 0.00002 :=
    Fill.Align.moved_cuts hθ 8
  have hk : |Outer.Arc.location 10 (Outer.Arc.argument θ) -
      Outer.curve (Outer.Wide13.cuts 11) (Outer.Wide13.argument θ)| < 0.00002 :=
    Fill.Align.moved_cuts hθ 9
  rw [abs_lt] at hh hk
  simp only [priorFourth,priorFifth,if_true]
  constructor <;> constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hh.1,hh.2,hk.1,hk.2]

theorem closer_fourth (hθ : |θ-phase| ≤ 0.021) (hmax : θ ≤ 3.356)
    (h : Fill.Align.arcItems classical θ c u v w) (he : Switches.energy u v w < 2.125e-11)
    (s : Bool) : |fourth s c-priorFourth s θ| < 0.047 := by
  have hk (i : Fin 8) (hi : i=0 ∨ i=7) :
      |c (Fill.Align.wideCut i)-Outer.Arc.location (Fill.slot i) (Outer.Arc.argument θ)| < 0.047 := by
    have hx := Fill.arc_weights (hθ.trans (by norm_num)) hmax i
    rw [if_pos hi] at hx
    exact Fill.displacement (h i) he (by norm_num) (by norm_num) (Fill.dens2432 rfl hx.le) (by norm_num)
  cases s
  · change |-c 3- -Outer.Arc.location 2 (Outer.Arc.argument θ)| < _
    rw [neg_sub_neg,abs_sub_comm]
    exact hk 0 (.inl rfl)
  exact hk 7 (.inr rfl)



end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end
end


open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 34000
set_option maxHeartbeats 17000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ δ : ℝ} {x : Fin 13 → ℝ} {n : Outer.Rows.Twelve.Panel}

def price12 (θ : ℝ) := classical.optimum+1.1e-16+Fill.pen θ

def credit12 (θ : ℝ) (x : Fin 13 → ℝ) (n : Outer.Rows.Twelve.Panel) :=
  TrialCost.credit classical 44 (Outer.Rows.Twelve.piecewise n x (Outer.Arc.argument θ))
    (price12 θ) (Fill.Align.portion classical θ x false)
    (Fill.Align.portion classical θ x true) 1.35 1e-11 1e-12

def compare12 (θ : ℝ) (x : Fin 13 → ℝ) (δ : ℝ) :=
  ∃ S, Outer.Rows.Twelve.Eligible classical x (Outer.Arc.argument θ) S ∧
    Outer.fittedJ (classical.source.restrict (Icc (-44) 44)) 0.04 S ≤ classical.optimum+δ

theorem debit12 (hθ : 0 ≤ θ) (hmax : θ ≤ 3.356)
    (hc : Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ))
    (hi : credit12 θ x n) (he : compare12 θ x δ) :
    ∃ w, Fill.pen θ + Switches.energy (Fill.Align.portion classical θ x false)
      (Fill.Align.portion classical θ x true) w < δ := by
  obtain ⟨S,hs,hv⟩ := he
  have hz := Outer.Rows.Twelve.arc_costs (θ:=θ) (j:=price12 θ)
    (u:=Fill.Align.portion classical θ x false) (v:=Fill.Align.portion classical θ x true)
    hθ hmax hc hs n hi hv
  have hb := Outer.Rows.Twelve.compare_arc (I:=classical.optimum) rfl hθ hmax hc hs n hz
  refine ⟨Outer.Debit.norm classical 44 (Outer.Rows.Twelve.piecewise n x (Outer.Arc.argument θ)) S,?_⟩
  change classical.optimum-classical.optimum+Switches.energy (Fill.Align.portion classical θ x false)
    (Fill.Align.portion classical θ x true)
    (Outer.Debit.norm classical 44 (Outer.Rows.Twelve.piecewise n x (Outer.Arc.argument θ)) S) ≤
    classical.optimum-price12 θ+6e-20+δ at hb
  unfold price12 at hb
  linarith only [hb]

/-- A common nominal comparison suffices for both stages. The second actual
    extension is only requested after phase localization to radius 0.12. -/
structure Comparison12 (θ : ℝ) (v : Fin 14 → ℝ) : Prop where
  trials : ∃ (x : Fin 13 → ℝ) (n : Outer.Rows.Twelve.Panel),
    Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ) ∧
    (∀ i, v (Fill.Align.wideCut i) = x (Fill.slot i)) ∧ credit12 θ x n ∧
    compare12 θ x 1.064e-9 ∧ (|θ-phase| < 0.12 → compare12 θ x 2.125e-11)

theorem Comparison12.items {v : Fin 14 → ℝ} (h : Comparison12 θ v)
    (hθ : 0 ≤ θ) (hmax : θ ≤ 3.356) (hp : v 7 = θ) :
    |θ-phase| < 0.021 ∧ ∃ u v' w, Fill.Align.arcItems classical θ v u v' w ∧
      Switches.energy u v' w < 2.125e-11 := by
  obtain ⟨x,n,hc,hs,hi,h₁,h₂⟩ := h.trials
  obtain ⟨_,h₃⟩ := debit12 hθ hmax hc hi h₁
  have hn := Fill.initial_phase hθ hmax h₃
  obtain ⟨w,h₄⟩ := debit12 hθ hmax hc hi (h₂ hn)
  obtain ⟨_,h₅,h₆⟩ := Fill.next_phase hn.le h₄
  exact ⟨h₅,_,_,w,Fill.Align.centered12 hs hp classical w,h₆⟩


def credit13 (θ : ℝ) (c : Fin 14 → ℝ) :=
  TrialCost.credit classical 49.4 (Fill.WideLift.signal θ c)
    (classical.optimum-4.324e-23+1e-7*(θ-phase)^2)
    (Fill.WideLift.part classical θ c false) (Fill.WideLift.part classical θ c true)
    1.5 3e-12 3e-12

def compare13 (θ : ℝ) (c : Fin 14 → ℝ) :=
  ∃ S, Eligible classical c (centers Outer.Wide13.cells (Outer.Wide13.argument θ)) S ∧
    Outer.fittedJ (classical.source.restrict (Icc (-49.4) 49.4)) 0.04 S ≤
      classical.optimum + 2*Fill.wide classical



end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end

-- WarmWide.lean
section
/-!
For the first thirteen-cell comparison the outer two switches are still
nominal. Work only with the cuts shared with the twelve-cell trial.
The first six rank reads at the actual cuts suffice for the seven core
cells. Each test on a polynomial bounds the center minus its incident cut.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 34000
set_option maxHeartbeats 19000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q : ℝ} {c d : Fin 14 → ℝ}

def pulse (T : ℝ → ℝ) (c : Fin 14 → ℝ) (i : Fin 13) : ℝ :=
  Outer.intervalMean classical T (c i.castSucc) (c i.succ)

theorem integral_flip (T : ℝ → ℝ) (a b : ℝ) :
    (∫ x in Ioc (-b) (-a), T (-x) ∂classical.source) =
      ∫ x in Ioc a b, T x ∂classical.source := by
  let m : MeasurableEquiv ℝ ℝ := ⟨⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩,measurable_neg,measurable_neg⟩
  have h (x : ℝ) : x ∈ Ioo (-b) (-a) ↔ -x ∈ Ioo a b := by
    constructor <;> intro hx <;> constructor <;> linarith only [hx.1,hx.2]
  have he : (Ioo (-b) (-a)).indicator (fun x => T (-x)) =
      ((Ioo a b).indicator T) ∘ (fun x => -x) := by
    funext x
    by_cases hx : x ∈ Ioo (-b) (-a)
    · rw [indicator_of_mem hx,Function.comp_apply,indicator_of_mem ((h x).mp hx)]
    rw [indicator_of_notMem hx,Function.comp_apply,indicator_of_notMem (mt (h x).mpr hx)]
  rw [←Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ←Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ←integral_indicator measurableSet_Ioo,←integral_indicator measurableSet_Ioo,he]
  exact neg_source.integral_comp m.measurableEmbedding _

theorem mean_flip (ht : T ∈ classical.canonical) (a b : ℝ) :
    Outer.intervalMean classical (sideLaw false T) (-b) (-a) =
      -Outer.intervalMean classical T a b := by
  have hh := integral_flip (fun _ => 1) a b
  simp only [setIntegral_const,smul_eq_mul,mul_one] at hh
  have he : sideLaw false T =ᵐ[classical.source.restrict (Ioc (-b) (-a))] fun x => -T (-x) :=
    ae_restrict_of_ae (side_valid ht false).2.symm
  rw [Outer.intervalMean,Outer.intervalMean,integral_congr_ae he,integral_neg,
    integral_flip,hh,neg_div]




/-- A comparison law coinciding with the canonical signal in the seven central
    cells only needs the two boundary conditions checked separately. -/
def corners (T : ℝ → ℝ) (θ : ℝ) (d : Fin 14 → ℝ) :=
  let A := centers Outer.Wide13.cells (Outer.Wide13.argument θ)
  ∃ S : ℝ → ℝ, Measurable S ∧
    (∀ i : Cell, 3 ≤ i.val → i.val ≤ 9 → S =ᵐ[laws classical d i] T) ∧
    (∃ l : Outer.Rows.Ray classical (Outer.Rows.leftward S) (-d 3) (-d 2) (-d 1) (-A 2),
     ∃ r : Outer.Rows.Ray classical S (d 10) (d 11) (d 12) (A 10),
       l.Last13 (-A 0) (-d 0) ∧ r.Last13 (A 12) (d 13)) ∧
    Outer.fittedJ (classical.source.restrict (Icc (-49.4) 49.4)) 0.04 S ≤
      classical.optimum + 2*Fill.wide classical



end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end
end

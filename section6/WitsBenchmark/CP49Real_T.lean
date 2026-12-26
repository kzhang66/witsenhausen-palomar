/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP48Direct_T
public import WitsBenchmark.V14CP45AllKnots
public import WitsBenchmark.V14OuterExcess
public import WitsBenchmark.V13EndPathKDirection

@[expose] public section

section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common
open Parameters Rows Rows.Thirteen Local13 Remote V13.FixedPath
set_option maxRecDepth 25000
set_option maxHeartbeats 11500000
set_option Elab.async false
variable {p : Parameters} {θ z : ℝ} {c : Cut → ℝ} {T : ℝ → ℝ}

/-- Both stopping rules start from the same signal. -/
def restricted (p : Parameters) := p.source.restrict (Icc (-49.4) 49.4)
instance finite (p : Parameters) : IsFiniteMeasure (restricted p) := by
  unfold restricted
  infer_instance

theorem nonzero (p : Parameters) : restricted p ≠ 0 := by
  have h := Outer.interval_mass_pos p (show (-49.4:ℝ) < 49.4 by norm_num)
  have hh := h.trans_le (measureReal_mono (Ioc_subset_Icc_self))
  intro he
  have := congrArg (fun μ : Measure ℝ => μ.real univ) he
  simp [restricted,Measure.real] at this
  unfold Measure.real at hh
  exact hh.ne' this

theorem support (p : Parameters) : ∀ᵐ x ∂restricted p, |x| ≤ 49.4 :=
  (ae_restrict_mem measurableSet_Icc).mono fun _ hx => abs_le.mpr hx

theorem compact_trial (θ : ℝ) (c : Cut → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ≤ 49.4 → |anchorSignal θ c x| ≤ C := by
  let f (i : Cell) (x : ℝ) := localPoly cells (argument θ) (refcut θ) i x + shift c (refcut θ) i
  have hb (i : Cell) : ∃ w : ℝ, 0 ≤ w ∧ ∀ x : ℝ, |x| ≤ 49.4 → |f i x| ≤ w := by
    have hc : Continuous (f i) := by
      apply Continuous.add _ continuous_const
      exact (Rows.Thirteen.trial_cont (cells i) (argument θ)).comp (show Continuous
        (fun x => 2*(x-refcut θ i.castSucc)/(refcut θ i.succ-refcut θ i.castSucc)-1) by fun_prop)
    obtain ⟨w,hw⟩ := (isCompact_Icc (a:=(-49.4:ℝ)) (b:=49.4)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨max w 0,le_max_right _ _,fun x hx => ?_⟩
    rw [←Real.norm_eq_abs]
    exact (hw x (abs_le.mp hx)).trans (le_max_left _ _)
  choose C hC hh using hb
  refine ⟨∑ i, C i,Finset.sum_nonneg fun i _ => hC i,fun x hx => ?_⟩
  unfold anchorSignal Rows.Thirteen.piecewise
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [indicator]
  split
  · exact hh i x hx
  simpa only [abs_zero] using hC i

theorem stopped_data (ht : Measurable T) (hm : Monotone T) (p : Parameters)
    (θ : ℝ) (c : Cut → ℝ) (z : ℝ) :
    ∃ M : ℝ, Data (restricted p) (anchorSignal θ c) (stopped T z-anchorSignal θ c) M := by
  obtain ⟨C,hC,hU⟩ := compact_trial θ c
  let B := |T (-49.4)|+|T 49.4|+|Trace.leftSignal T z|+|Trace.leftSignal (flipLaw T) z|
  have hB : 0 ≤ B := by unfold B; positivity
  have hT (x : ℝ) (hx : |x| ≤ 49.4) : |stopped T z x| ≤ B := by
    have hl := hm (abs_le.mp hx).1
    have hr := hm (abs_le.mp hx).2
    have h : |T x| ≤ |T (-49.4)|+|T 49.4| := by
      rw [abs_le]
      constructor
      · linarith only [hl,neg_le_abs (T (-49.4)),abs_nonneg (T 49.4)]
      · linarith only [hr,le_abs_self (T 49.4),abs_nonneg (T (-49.4))]
    unfold stopped B
    split
    · linarith only [abs_nonneg (T (-49.4)),abs_nonneg (T 49.4),
        abs_nonneg (Trace.leftSignal (flipLaw T) z)]
    split
    · rw [abs_neg]
      linarith only [abs_nonneg (T (-49.4)),abs_nonneg (T 49.4),abs_nonneg (Trace.leftSignal T z)]
    linarith only [h,abs_nonneg (Trace.leftSignal T z),abs_nonneg (Trace.leftSignal (flipLaw T) z)]
  have hU' : Measurable (anchorSignal θ c) := trial_measurable _ _ _ _
  refine ⟨1+B+C,nonzero p,by linarith only [hB,hC],hU',(stop_measurable ht z).sub hU',?_⟩
  filter_upwards [support p] with x hx
  refine ⟨by linarith only [hU x hx,hB],?_⟩
  rw [Pi.sub_apply]
  exact (abs_sub _ _).trans ((add_le_add (hT x hx) (hU x hx)).trans (by linarith))

def scoreNorm (p : Parameters) (θ : ℝ) (c : Cut → ℝ) :=
  Real.sqrt (∫ x, (gradient (restricted p) id (anchorSignal θ c) 0 0.04 x)^2 ∂restricted p)

private theorem same_gradient {μ : Measure ℝ} {U S : ℝ → ℝ} :
    gradient μ id U S 0.04 = gradient μ id U 0 0.04 := by
  funext x
  have hp : V13.FixedPath.post μ U S 0 = V13.FixedPath.post μ U 0 0 := by
    funext y
    simp only [V13.FixedPath.post, V13.FixedPath.mass,avg,V13.FixedPath.position,V13.FixedPath.factor,
      V13.FixedPath.bell,atTime,zero_mul,add_zero]
  rw [gradient,gradient,hp]

theorem stopped_gradient (ht : Measurable T) (hm : Monotone T)
    (p : Parameters) (θ : ℝ) (c : Cut → ℝ) (z : ℝ) :
    -2*rowError p T θ c z * scoreNorm p θ c ≤
      deriv (path p 49.4 (anchorSignal θ c) (stopped T z)) 0 := by
  obtain ⟨M,h⟩ := stopped_data ht hm p θ c z
  have hn := norm_sq p 49.4 (anchorSignal θ c) (stopped T z)
  have hu : 0 ≤ rowError p T θ c z := Real.sqrt_nonneg _
  have hd := directional_bound h (effort_data h (by norm_num : (0:ℝ) ≤ 49.4) (support p))
    0.04 hu hn
  rw [same_gradient,←along_cost h] at hd
  exact hd

/-- A single, direction-independent scalar test covers every monotone extension
    and every stopping point. The two moments are computed at the displaced
    cuts, with the full source restriction used in the paper. -/
def available (p : Parameters) (θ : ℝ) (c : Cut → ℝ) :=
  let w := V p θ c
  let A := Real.sqrt ((1e-14:ℝ)^2+2.3*(5e-11)^2*w)
  fittedJ (restricted p) 0.04 (anchorSignal θ c) - rowValue p θ +
    5.6*A*w + 1.5*1e-14*w -
    (0.020*(part p θ c false)^2+0.063*(part p θ c true)^2)

def required (p : Parameters) (θ : ℝ) (c : Cut → ℝ) :=
  let A := Real.sqrt ((1e-14:ℝ)^2+2.3*(5e-11)^2*V p θ c)
  (max (scoreNorm p θ c-A) 0)^2/0.032

theorem all_stops (ht : Measurable T) (hm : Monotone T)
    (hs : required p θ c ≤ available p θ c) (z : ℝ) :
    gramBound p T θ c z := by
  let w := V p θ c
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  let A := Real.sqrt ((1e-14:ℝ)^2+2.3*(5e-11)^2*w)
  let g := max (scoreNorm p θ c-A) 0
  let B := fittedJ (restricted p) 0.04 (anchorSignal θ c) - rowValue p θ + 5.6*A*w + 1.5*1e-14*w
  have hA : A^2 = (1e-14:ℝ)^2+2.3*(5e-11)^2*w := Real.sq_sqrt (by positivity)
  refine ⟨A,hA,⟨B,g^2,g,le_rfl,?_,?_,?_⟩⟩
  · change g^2/0.032 ≤ B - _ at hs
    rw [show (0.04:ℝ)-0.008=0.032 by norm_num]
    linarith only [hs]
  · rw [path,show along (anchorSignal θ c) (stopped T z) 0 = anchorSignal θ c by
      funext x; simp [along]]
    unfold B restricted w
    exact le_of_eq (by ring)
  have hg : scoreNorm p θ c-A ≤ g := le_max_left _ _
  have hn : 0 ≤ rowError p T θ c z := Real.sqrt_nonneg _
  refine le_trans ?_ (stopped_gradient ht hm p θ c z)
  change -2*(A+g)*rowError p T θ c z ≤ _
  linarith only [mul_le_mul_of_nonneg_right hg hn]

end Wits.Gaussian.V14.Outer.Debit.Common

end
end

section

/-! One estimate computed solely at the displaced reference suffices
for both stopping points, even though the competitor need not be smooth. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference Remote Trace Gain Inward Inward.Reach Inward.Reach.Joint
open V13.FixedPath Link MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Debit Outer.Rows.Thirteen
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {c : Fin 14 → ℝ}

theorem spare_agrees (θ : ℝ) (c : Fin 14 → ℝ) :
    Common.available classical θ c = surplus θ c := by rfl

theorem comparisons_of_scalar (ht : T ∈ classical.canonical)
    (d : Numerics T θ c)
    (hh : Common.required classical θ c ≤ Common.available classical θ c) :
    Comparisons T θ c := by
  have hall := Common.all_stops ht.1.sig (ordered_policy ht) hh
  exact comparisons_iff_grams.mpr ⟨d,hall 47,hall 48.5⟩

theorem checks_of_scalar (h : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hs : ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ →
      Numerics T θ (grid ht θ) ∧
      Common.required classical θ (grid ht θ) ≤ Common.available classical θ (grid ht θ)) :
    ChecksAt Stable := by
  apply (checks_iff_comparisons h hc he).mpr
  intro V hV t ho
  obtain ⟨d,hh⟩ := hs V hV t ho
  exact comparisons_of_scalar hV d hh

end Wits.Gaussian.V14.InnerPaper.Near

end
end

section

/-! A displacement estimate prior to either Gram comparison. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof
open Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {T S h : ℝ → ℝ} {θ a b A : ℝ} {c : Fin 14 → ℝ}

theorem Numerics.four_cuts (d : Numerics T θ c) (s : Bool) :
    |previous s c-previous s (refcut θ)| ≤ 0.35 ∧
    |Outer.Debit.position s c-Outer.Debit.position s (refcut θ)| ≤ 0.45 := by
  have h := d.outward s
  constructor
  · obtain ⟨ha,hb⟩ := abs_le.mp (fifth_near d.close s)
    rw [abs_le]
    constructor <;> linarith only [ha,hb,h.previous.1,h.previous.2]
  have hw := (Align.local_radius d.close s ⟨h.last.1.le,h.last.2⟩).le
  cases s <;> exact hw

theorem Numerics.moved (ht : T ∈ classical.canonical) (d : Numerics T θ (grid ht θ)) :
    Moved (grid ht θ) (refcut θ) := by
  refine ⟨rfl,rfl,?_⟩
  intro i
  by_cases h₀ : i = 0
  · subst i
    rw [cuts_eq,(anchored_switches θ).1,show grid ht θ 0 = -49.4 by rfl,
      sub_self,abs_zero,show displacement 0 = 0 by decide +kernel]
    norm_num [Outer.Rows.coord]
  by_cases h₇ : i = 7
  · subst i
    rw [cuts_eq,(anchored_switches θ).2.2,grid_anchor,sub_self,abs_zero,
      show displacement 7 = 0 by decide +kernel]
    norm_num [Outer.Rows.coord]
  by_cases h₁ : i = 13
  · subst i
    rw [cuts_eq,(anchored_switches θ).2.1,show grid ht θ 13 = 49.4 by rfl,
      sub_self,abs_zero,show displacement 13 = 0 by decide +kernel]
    norm_num [Outer.Rows.coord]
  by_cases h₁' : i = 1
  · subst i
    have h := (Numerics.four_cuts d false).2
    change |-grid ht θ 1 - -refcut θ 1| ≤ 0.45 at h
    rw [neg_sub_neg,abs_sub_comm] at h
    rw [show displacement 1=450 by decide +kernel]
    simpa only [show Outer.Rows.coord 450 = 0.45 by norm_num [Outer.Rows.coord]] using h
  by_cases h₂ : i = 2
  · subst i
    have h := (Numerics.four_cuts d false).1
    change |-grid ht θ 2 - -refcut θ 2| ≤ 0.35 at h
    rw [neg_sub_neg,abs_sub_comm] at h
    rw [show displacement 2=350 by decide +kernel]
    simpa only [show Outer.Rows.coord 350 = 0.35 by norm_num [Outer.Rows.coord]] using h
  by_cases h₃ : i = 11
  · subst i
    rw [show displacement 11=350 by decide +kernel,
        show Outer.Rows.coord 350 = 0.35 by norm_num [Outer.Rows.coord]]
    exact (Numerics.four_cuts d true).1
  by_cases h₄ : i = 12
  · subst i
    rw [show displacement 12=450 by decide +kernel,
        show Outer.Rows.coord 450 = 0.45 by norm_num [Outer.Rows.coord]]
    exact (Numerics.four_cuts d true).2
  have h0 : i.val ≠ 0 := fun h => h₀ (Fin.ext h)
  have h1 : i.val ≠ 1 := fun h => h₁' (Fin.ext h)
  have h2 : i.val ≠ 2 := fun h => h₂ (Fin.ext h)
  have h11 : i.val ≠ 11 := fun h => h₃ (Fin.ext h)
  have h12 : i.val ≠ 12 := fun h => h₄ (Fin.ext h)
  have h13 : i.val ≠ 13 := fun h => h₁ (Fin.ext h)
  exact d.seven i (by omega) (by omega) h₇

theorem checks_from_region (h : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hg : ∀ θ c, |θ-phase| ≤ 0.00026 → Moved c (refcut θ) →
      Common.required classical θ c ≤ Common.available classical θ c) :
    ChecksAt Stable ↔ ∀ V, ∀ ht : V ∈ classical.canonical, ∀ θ, oriented V θ →
      Numerics V θ (grid ht θ) := by
  refine ⟨fun hd V ht t ho => ((checks_iff_grams h hc he).mp hd V ht t ho).1,?_⟩
  intro hd
  apply checks_of_scalar h hc he
  intro V ht t ho
  have d := hd V ht t ho
  exact ⟨d,hg _ _ d.close (Numerics.moved ht d)⟩

end Wits.Gaussian.V14.InnerPaper.Near

end
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference Remote Trace Gain Inward Inward.Reach Inward.Reach.Joint
open Inward.Jumps V13.FixedPath Link MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Debit Outer.Rows.Thirteen SplitTotals
open Phase.Hessian Phase.Hessian.Tight
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 36000
set_option Elab.async false

/-- Observations are tested in each outward direction on the very same
representative to which both stopping-time comparisons are applied. -/
def BandTests : Prop :=
  ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ →
    Numerics T θ (grid ht θ) →
    (radius T θ (moves θ (grid ht θ)) ≤ 4.276e-11 → ∀ s, RayProof.bands s T false) ∧
    (radius T θ (moves θ (grid ht θ)) ≤ 3.263e-12 → ∀ s, RayProof.bands s T true)







end Wits.Gaussian.V14.InnerPaper.Near

namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid Outer.Rows.Thirteen
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
open InnerPaper.Near Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Phase.Hessian Phase.Hessian.Tight
set_option maxRecDepth 36000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false

end Wits.Gaussian.V14.Inward.Jumps
end

/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14StableFour
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import WitsBenchmark.CP48Later
public import WitsBenchmark.V14StableStep
public import WitsBenchmark.CP48Prior_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper
open Parameters Reference Remote V13.FixedPath MatrixProof Inward Inward.Reach Inward.Reach.Joint Inward.Jumps Trace
end Wits.Gaussian.V14.InnerPaper
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {T S h : ℝ → ℝ} {θ a b A : ℝ} {c : Fin 14 → ℝ}

variable {s r : ℝ}
structure Endpoints (V : ℝ → ℝ) (a s r A : ℝ) : Prop where
  previous : s ∈ Icc (31.90:ℝ) 32.04
  last : r ∈ Ioc (39.93:ℝ) 40.81
  branches : 23.87 ≤ a → Outer.Branch (pieceAt V s) a s ∧ Outer.Branch (pieceAt V r) s r
  gap : Outer.retainedLower s ≤ Outer.intervalMean classical V s r -
    Outer.intervalMean classical V a s
  offset : Outer.intervalMean classical V s r-s ≤ 4.15
  lo : A-0.57 ≤ V a
  hi : leftSignal V s ≤ A+0.57
  jump : 4.2 ≤ V r-leftSignal V r
  risk : R (classical.fit V) (V r) < 0.22
  incoming : 3.25 < V r-r → ∀ x ∈ Ioc r (r+3.25), V x ≤ V r+0.074*(x-r)

theorem endpoint_side (ht : T ∈ classical.canonical) (k : Bool)
    (ha : 23.87 ≤ a) (hn : Next (sideLaw k T) a s) (hn' : Next (sideLaw k T) s r)
    (hA : 25.3 < A) (d : Endpoints (sideLaw k T) a s r A) :
    Nonempty (Active classical (orient k T) (orient k (classical.fit T)) a s r A (sideLaw k T r)) := by
  let V := sideLaw k T
  have hv : V ∈ classical.canonical := (side_valid ht k).1
  obtain ⟨hf,hg⟩ := d.branches ha
  have he : Outer.retainedLower s ≤ Outer.intervalMean classical (pieceAt V r) s r -
      Outer.intervalMean classical (pieceAt V s) a s := by
    rw [piece_mean,piece_mean]
    exact d.gap
  have hh : Outer.intervalMean classical (pieceAt V r) s r - s ≤ 4.15 := by
    rw [piece_mean];exact d.offset
  have hw := strip_from_endpoints hv d.lo d.hi
  have hs : ∀ x ∈ Ioo a s, |pieceAt V s x-A| ≤ 0.57 := by
    intro z hz
    rw [piece_inner hz.2]
    exact hw z hz
  rw [←side_fit ht k]
  refine ⟨⟨pieceAt V s,pieceAt V r,hn.1,d.previous,d.last,by linarith only [d.previous.2,ha],
    hf,hg,he,hh,?_,?_,?_,center_exists hn.1 d.previous d.last hf hg hs hA he hh,
    (Remote.canonical_policy hv).opt r,?_,d.risk,?_⟩⟩
  · intro x hx
    rw [side_eq ht k (hn.2 _ hx)]
    exact hw x hx
  · exact fun _ hx => (side_eq ht k (hn.2 _ hx)).trans (piece_inner hx.2).symm
  · exact fun _ hx => (side_eq ht k (hn'.2 _ hx)).trans (piece_inner hx.2).symm
  · rw [piece_right]
    exact d.jump
  intro he x hx
  exact (side_le ht k x).trans (d.incoming he x hx)

structure Sides (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) : Prop where
  close : |θ-pinned| ≤ 0.00026
  seven : ∀ i : Fin 14, 3 ≤ i.val → i.val ≤ 10 → i ≠ 7 →
    |c i-refcut θ i| ≤ Outer.Rows.coord (displacement i)
  tips : ∀ i : Fin 13, 3 ≤ i.val → i.val ≤ 9 →
    fixedCenter θ i-0.57 ≤ T (c i.castSucc) ∧
    leftSignal T (c i.succ) ≤ fixedCenter θ i+0.57
  outward : ∀ s, Endpoints (sideLaw s T) (fourth s c) (previous s c)
    (Outer.Debit.position s c) (outgoing s θ)
  payment : 0 ≤ surplus θ c
  stop47 : slopeTest T θ c 47
  stop485 : slopeTest T θ c 48.5

def Short (T : ℝ → ℝ) (c : Fin 14 → ℝ) :=
  ∀ i : Fin 13, 3 ≤ i.val → i.val ≤ 9 →
    leftSignal T (c i.succ) - T (c i.castSucc) ≤ 0.42 ∨
      stableOn T (c i.castSucc) (c i.succ)

def Stable (T : ℝ → ℝ) (c : Fin 14 → ℝ) :=
  ∀ i : Fin 13, 3 ≤ i.val → i.val ≤ 9 → stableOn T (c i.castSucc) (c i.succ)

theorem fifth_near (hθ : |θ-pinned| ≤ 0.00026) (s : Bool) :
    |previous s (refcut θ)-31.9721| ≤ 0.00038 := by
  have hm : |previous s (refcut θ)-previous s (refcut phase)| ≤ 1.34*|θ-phase| := by
    cases s
    · change |-refcut θ 2 - -refcut phase 2| ≤ _
      rw [neg_sub_neg,abs_sub_comm]
      exact (Align.movement hθ 2 0).1
    exact (Align.movement hθ 11 0).1
  have hz : |previous s (refcut phase)-31.9721| ≤ 0.000004 := by
    have hL : Align.val 0 (Outer.Local13.cuts 2) = -25577677512590724224800 := by decide +kernel
    have hR : Align.val 0 (Outer.Local13.cuts 11) = 25577677512590866040800 := by decide +kernel
    cases s <;>
      norm_num [previous,refcut,Align.arguments.2,Outer.Local13.location,Outer.curve,
        Align.zero_curve,hL,hR,Outer.ordinate,Outer.scale,abs_le]
  have hp : |θ-phase| ≤ 0.00026 := hθ
  exact (abs_sub_le _ _ _).trans ((add_le_add hm hz).trans (by linarith only [hp]))

theorem four_cuts (d : Sides T θ c) (s : Bool) :
    |previous s c-previous s (refcut θ)| ≤ 0.35 ∧
    |Outer.Debit.position s c-Outer.Debit.position s (refcut θ)| ≤ 0.45 := by
  have h := d.outward s
  constructor
  · obtain ⟨ha,hb⟩ := abs_le.mp (fifth_near d.close s)
    rw [abs_le]
    constructor <;> linarith only [ha,hb,h.previous.1,h.previous.2]
  have hw := (Align.local_radius d.close s ⟨h.last.1.le,h.last.2⟩).le
  cases s <;> exact hw

theorem real_grid (ht : T ∈ classical.canonical) (d : Sides T θ (grid ht θ)) :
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
    have h := (four_cuts d false).2
    change |-grid ht θ 1 - -refcut θ 1| ≤ 0.45 at h
    rw [neg_sub_neg,abs_sub_comm] at h
    rw [show displacement 1=450 by decide +kernel]
    simpa only [show Outer.Rows.coord 450 = 0.45 by norm_num [Outer.Rows.coord]] using h
  by_cases h₂ : i = 2
  · subst i
    have h := (four_cuts d false).1
    change |-grid ht θ 2 - -refcut θ 2| ≤ 0.35 at h
    rw [neg_sub_neg,abs_sub_comm] at h
    rw [show displacement 2=350 by decide +kernel]
    simpa only [show Outer.Rows.coord 350 = 0.35 by norm_num [Outer.Rows.coord]] using h
  by_cases h₃ : i = 11
  · subst i
    rw [show displacement 11=350 by decide +kernel,
        show Outer.Rows.coord 350 = 0.35 by norm_num [Outer.Rows.coord]]
    exact (four_cuts d true).1
  by_cases h₄ : i = 12
  · subst i
    rw [show displacement 12=450 by decide +kernel,
        show Outer.Rows.coord 450 = 0.45 by norm_num [Outer.Rows.coord]]
    exact (four_cuts d true).2
  have h0 : i.val ≠ 0 := fun h => h₀ (Fin.ext h)
  have h1 : i.val ≠ 1 := fun h => h₁' (Fin.ext h)
  have h2 : i.val ≠ 2 := fun h => h₂ (Fin.ext h)
  have h11 : i.val ≠ 11 := fun h => h₃ (Fin.ext h)
  have h12 : i.val ≠ 12 := fun h => h₄ (Fin.ext h)
  have h13 : i.val ≠ 13 := fun h => h₁ (Fin.ext h)
  exact d.seven i (by omega) (by omega) h₇

theorem by_traces (ht : T ∈ classical.canonical) (hl : A-0.57 ≤ T a)
    (hu : leftSignal T b ≤ A+0.57) (hw : leftSignal T b-T a ≤ 0.42) :
    Outer.Rows.Core (Outer.Rows.cellLaw classical a b) T A := by
  have h : ∀ᵐ y ∂Outer.Rows.cellLaw classical a b, T y ∈ Icc (T a) (leftSignal T b) :=
    trace_mass ht
  refine ⟨?_,Icc (T a) (leftSignal T b),?_,h⟩
  · filter_upwards [h] with y hy
    rw [abs_le]
    constructor <;> linarith only [hl,hu,hy.1,hy.2]
  intro x hx y hy
  linarith only [hx.2,hy.1,hw]

theorem start_from_tariff (hj : benchmark-Rule.centralOpt < 4.32112013e-23) (hc : PanelPrice)
    (ht : T ∈ classical.canonical) (d : Sides T θ (grid ht θ)) (w : Short T (grid ht θ)) :
    Earlier T θ (grid ht θ) (rayEnd T (grid ht θ)) := by
  have hm := real_grid ht d
  obtain ⟨hb,hf⟩ := (two_screen_iff T θ (grid ht θ)).mpr ⟨d.payment,d.stop47,d.stop485⟩
  refine ⟨d.close,hm,?_,?_,early_tariff hj hc d.close,hb,hf⟩
  · intro i hl hu
    obtain ⟨h₁,h₂⟩ := d.tips i hl hu
    rcases w i hl hu with h|h
    · exact by_traces ht h₁ h₂ h
    have hn := consecutive ht θ i (by omega) (by omega)
    exact (trace_cell ht ⟨h₁,h₂,(bending_iff ht hn.1).mpr ⟨next_cont ht hn,h⟩⟩
      (central_width d.close hm i hl hu)).1
  intro s
  obtain ⟨ha,hb⟩ := grid_out ht θ s
  exact endpoint_side ht s (fourth_low d.close hm s) ha hb (outer_nominal d.close s) (d.outward s)

theorem regular (ht : T ∈ classical.canonical) (w : Stable T (grid ht θ)) :
    Middle T (grid ht θ) := by
  intro i hl hu
  have hn := consecutive ht θ i (by omega) (by omega)
  exact regular_cell ht (trace_mass ht) ((bending_iff ht hn.1).mpr ⟨next_cont ht hn,w i hl hu⟩)

def ChecksAt (P : (ℝ → ℝ) → (Fin 14 → ℝ) → Prop) : Prop :=
  ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ →
    Sides T θ (grid ht θ) ∧ P T (grid ht θ)

end Wits.Gaussian.V14.InnerPaper.Near
end

section
/-! Put the realized positive and reflected negative arcs on the seven
unclipped middle cells. The bounds for the fourth cut in either
direction use four jumps obtained from E.10 alone. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Stability
open Parameters Reference Remote Trace Gain MatrixProof Outer.Debit
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b c p q x y θ : ℝ}

theorem right_cut (h : Next T a b) (hj : x ∈ jumps T) (hx : a < x) :
    b ≤ x := le_of_not_gt fun h' => h.2 x ⟨hx,h'⟩ hj

theorem left_cut (h : Next T a b) (hj : x ∈ jumps T) (hx : x < b) :
    x ≤ a := le_of_not_gt fun h' => h.2 x ⟨h',hx⟩ hj

theorem right_three (ht : T ∈ classical.canonical) (ho : oriented T θ) (hp : Four T) :
    walk ht θ 3 < 37.3 := by
  obtain ⟨a,b,c,d,h₀,hab,hbc,hcd,hd,ha,hb,hc,hd'⟩ := hp
  have hθ : θ ≤ a := by
    simpa only [abs_of_nonneg ho.2.1,abs_of_pos h₀] using ho.1.2 a ha
  have h₁ : walk ht θ 1 ≤ b := right_cut (walk_next ht θ 0) hb (hθ.trans_lt hab)
  have h₂ : walk ht θ 2 ≤ c := right_cut (walk_next ht θ 1) hc (h₁.trans_lt hbc)
  exact (right_cut (walk_next ht θ 2) hd' (h₂.trans_lt hcd)).trans_lt hd

theorem left_four (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hp : Four (sideLaw false T)) : -37.3 < walk ht θ (-4) := by
  obtain ⟨a,b,c,d,h₀,hab,hbc,hcd,hd,ha,hb,hc,hd'⟩ := hp
  have ret (t : ℝ) (h : t ∈ jumps (sideLaw false T)) : -t ∈ jumps T :=
    (jump_reflect ht (side_valid ht false).1 (side_valid ht false).2 t).mp h
  have hθ : -a < θ := (neg_lt_zero.mpr h₀).trans_le ho.2.1
  have h₁ : -a ≤ walk ht θ (-1) := left_cut (walk_next ht θ (-1)) (ret a ha) hθ
  have h₂ : -b ≤ walk ht θ (-2) :=
    left_cut (walk_next ht θ (-2)) (ret b hb) ((neg_lt_neg hab).trans_le h₁)
  have h₃ : -c ≤ walk ht θ (-3) :=
    left_cut (walk_next ht θ (-3)) (ret c hc) ((neg_lt_neg hbc).trans_le h₂)
  exact (neg_lt_neg hd).trans_le
    (left_cut (walk_next ht θ (-4)) (ret d hd') ((neg_lt_neg hcd).trans_le h₃))

theorem locate (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hp : Four T) (hn : Four (sideLaw false T))
    (i : Fin 13) (hl : 3 ≤ i.val) (hu : i.val ≤ 9) :
    -37.3 < grid ht θ i.castSucc ∧ grid ht θ i.succ < 37.3 := by
  rw [grid_inside ht θ i.castSucc (show 0 < i.val by omega) (show i.val < 13 by omega),
    grid_inside ht θ i.succ (Nat.succ_pos _) (show i.val+1 < 13 by omega)]
  exact ⟨(left_four ht ho hn).trans_le ((walk_strict ht θ).monotone
    (show (-4:ℤ) ≤ (i.castSucc.val:ℤ)-7 by change (-4:ℤ) ≤ (i.val : ℤ)-7; omega)),
    ((walk_strict ht θ).monotone
      (show (i.succ.val:ℤ)-7 ≤ 3 by simp only [Fin.val_succ]; omega)).trans_lt (right_three ht ho hp)⟩

theorem reflected_curvature (ht : T ∈ classical.canonical) (z : ℝ) :
    deriv (deriv (R (classical.fit (sideLaw false T)))) (-z) =
      deriv (deriv (R (classical.fit T))) z := by
  have h : R (classical.fit (sideLaw false T)) = fun t => R (classical.fit T) (-t) := by
    rw [side_fit ht false]
    exact funext (reflect_risk ht.1.recv)
  have h' : deriv (R (classical.fit (sideLaw false T))) =
      fun t => -deriv (R (classical.fit T)) (-t) := by
    funext t
    rw [h,deriv_comp_neg]
  erw [h',deriv.neg,deriv_comp_neg,neg_neg,neg_neg]

theorem reflected_stable (ht : T ∈ classical.canonical)
    (hn : Next T a b) (hs : stableOn (sideLaw false T) (-b) (-a)) :
    stableOn T a b := by
  obtain ⟨hu,he⟩ := side_valid ht false
  have hn' : Next (sideLaw false T) (-b) (-a) := by
    refine ⟨neg_lt_neg hn.1,?_⟩
    intro z hz hj
    exact hn.2 (-z) ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
      ((jump_reflect ht hu he z).mp hj)
  have hb := (bending_iff hu hn'.1).mpr ⟨next_cont hu hn',hs⟩
  filter_upwards [Outer.Rows.cell_ae classical a b] with x hx
  have hx' : -x ∈ Ioo (-b) (-a) := ⟨neg_lt_neg hx.2,neg_lt_neg hx.1⟩
  have hr := hb _ (trace_range hu hx')
  have hEq : -T x = sideLaw false T (-x) := by
    have h₀ := side_eq ht false (hn'.2 (-x) hx')
    change -T (- -x) = _ at h₀
    rwa [neg_neg] at h₀
  rw [←hEq,reflected_curvature ht] at hr
  exact hr

theorem to_grid (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hp : ∀ V ∈ classical.canonical, Four V)
    (hs : ∀ V ∈ classical.canonical, ∀ p q : ℝ, q ∈ Icc (0:ℝ) 41 →
      p ∈ jumps V → q ∈ jumps V → Next V p q → stableOn V p q)
    (i : Fin 13) (hl : 3 ≤ i.val) (hu : i.val ≤ 9) :
    stableOn T (grid ht θ i.castSucc) (grid ht θ i.succ) := by
  obtain ⟨hu',he⟩ := side_valid ht false
  obtain ⟨h₁,h₂⟩ := locate ht ho (hp T ht) (hp _ hu') i hl hu
  have ha := grid_jump ht ho i.castSucc (show 0 < i.val by omega) (show i.val < 13 by omega)
  have hb := grid_jump ht ho i.succ (Nat.succ_pos _) (show i.val+1 < 13 by omega)
  have hn := consecutive ht θ i (by omega) (by omega)
  rcases le_or_gt 0 (grid ht θ i.succ) with h|h
  · exact hs T ht _ _ ⟨h,by linarith only [h₂]⟩ ha hb hn
  have hm (t : ℝ) (hj : t ∈ jumps T) : -t ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht hu' he,neg_neg]
  apply reflected_stable ht hn
  refine hs _ hu' _ _ ⟨by linarith only [h,hn.1],by linarith only [h₁]⟩ (hm _ hb) (hm _ ha) ?_
  refine ⟨neg_lt_neg hn.1,?_⟩
  intro z hz hj
  exact hn.2 (-z) ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
    ((jump_reflect ht hu' he z).mp hj)

end Wits.Gaussian.V14.Inward.Reach.Joint.Stability
end
end

section
/-! A canonical branch determines the half-curvature on its actual open
interval. Endpoints are excluded only using the original Gaussian cell law. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Reference Parameters Trace Local Local.Low Packet PacketEstimate
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option Elab.async false
set_option autoImplicit false
variable {T f : ℝ → ℝ} {a b c ℓ r x : ℝ}

theorem slope_to_half {d h : ℝ} (hd : 0 < d) (hs : d < 0.04164)
    (he : (0.04+h)*d = 0.04) : 0.9206 < h := by
  apply lt_of_mul_lt_mul_right _ hd.le
  linarith only [hs,he]

theorem stable_of_interior
    (hh : ∀ x ∈ Ioo ℓ r, 0.92 ≤ deriv (deriv (R (classical.fit T))) (T x)/2) :
    stableOn T ℓ r := by
  filter_upwards [Outer.Rows.cell_ae classical ℓ r] with x hx
  exact hh x hx

theorem stable_of_complete (ht : T ∈ classical.canonical)
    (ha : Adjacent.CompleteArc classical T a ℓ r)
    (hs : Adjacent.BranchResult classical (classical.fit T)
      (inverseBranch (R (classical.fit T)) a) ℓ r)
    (he : EqOn (inverseBranch (R (classical.fit T)) a) T (Ioo ℓ r)) :
    stableOn T ℓ r := by
  refine stable_of_interior (fun x hx => ?_)
  have hc := Ioo_subset_Icc_self hx
  have hd := physical_branch ht (ha x hc).2 (ha x hc).1
  rw [←he hx]
  exact (by norm_num : (0.92:ℝ) ≤ 0.9206).trans
    (slope_to_half hd.2.2.1 (hs.slope x hc).2 hd.2.2.2).le

/-- The state identity also supplies the same equation on an arbitrary
positive-slope canonical branch. This avoids reconstructing a basin when
a located E.16 result already provides the slope and the realized branch. -/
theorem half_at (ht : T ∈ classical.canonical)
    (hs : deriv T x ∈ Ioo (0.021:ℝ) 0.04164) :
    0.9206 < deriv (deriv (R (classical.fit T))) (T x)/2 := by
  have hp : 0 < deriv T x := (by norm_num : (0:ℝ)<0.021).trans hs.1
  have hd : DifferentiableAt ℝ T x := by
    by_contra hn
    exact hp.ne' (deriv_zero_of_not_differentiableAt hn)
  have hr := ((analytic_row ht (T x)).deriv).differentiableAt.hasDerivAt
  have hh : HasDerivAt (state T)
      (1+(2*0.04)⁻¹*deriv (deriv (R (classical.fit T))) (T x)) (T x) :=
    (hasDerivAt_id' (T x)).add (hr.const_mul (2*0.04)⁻¹)
  have he := hh.comp x hd.hasDerivAt
  rw [show state T ∘ T = id by exact funext (state_identity ht)] at he
  have hw := he.unique (hasDerivAt_id x)
  exact slope_to_half hp hs.2 (by linarith only [hw])

theorem stable_of_result (ht : T ∈ classical.canonical)
    (hs : Adjacent.BranchResult classical (classical.fit T) f ℓ r)
    (he : EqOn f T (Ioo ℓ r)) : stableOn T ℓ r := by
  refine stable_of_interior (fun x hx => ?_)
  have h : f =ᶠ[𝓝 x] T := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using he hy
  have h₀ := hs.slope x (Ioo_subset_Icc_self hx)
  rw [h.deriv_eq] at h₀
  exact (by norm_num : (0.92:ℝ) ≤ 0.9206).trans (half_at ht h₀).le

theorem stable_of_regular (hs : Regular (R (classical.fit T)) a ℓ r)
    (he : EqOn (inverseBranch (R (classical.fit T)) a) T (Ioo ℓ r)) :
    stableOn T ℓ r := by
  refine stable_of_interior (fun x hx => ?_)
  rw [←he hx]
  exact (by norm_num : (0.92:ℝ) ≤ 0.9294).trans (hs x (Ioo_subset_Icc_self hx)).2.2.1.le

theorem packet_regular (hp : MainAndOuter (R (classical.fit T)) T)
    (ha : Center (R (classical.fit T)) a) (hw : |a| ≤ 4)
    (hl : Junction (R (classical.fit T)) c a ℓ)
    (hr : Junction (R (classical.fit T)) a b r) :
    Regular (R (classical.fit T)) a ℓ r := by
  obtain ⟨u,l,v,t,hu,hv,h⟩ := hp.1 a ha hw
  have hvb := Geo.next_unique hv.pair hr.pair
  subst v
  have huc : u=c := by
    rcases lt_trichotomy u c with he|he|he
    · exact (not_le_of_gt hl.pair.2.2.1 (hu.pair.2.2.2 c hl.pair.1 he)).elim
    · exact he
    exact (not_le_of_gt hu.pair.2.2.1 (hl.pair.2.2.2 u hu.pair.1 he)).elim
  subst u
  have he := (hl.unique l hu.cut).mp ((hu.unique l hu.cut).mpr rfl)
  have hf := (hr.unique t hv.cut).mp ((hv.unique t hv.cut).mpr rfl)
  subst l
  subst t
  exact h

theorem stable_of_packet (hp : MainAndOuter (R (classical.fit T)) T)
    (ha : Center (R (classical.fit T)) a) (hw : |a| ≤ 4)
    (hl : Junction (R (classical.fit T)) c a ℓ)
    (hr : Junction (R (classical.fit T)) a b r)
    (he : EqOn (inverseBranch (R (classical.fit T)) a) T (Ioo ℓ r)) :
    stableOn T ℓ r := by
  exact stable_of_regular (packet_regular hp ha hw hl hr) he

theorem packet_eq (ht : T ∈ classical.canonical)
    (hl : Junction (R (classical.fit T)) c a ℓ)
    (hb : r ≤ b)
    (hr : ∀ z ∈ Icc a b, Tie (R (classical.fit T)) z ↔ z = r)
    (ho : ∀ z ∈ Icc a r, BranchData (R (classical.fit T)) a z) :
    EqOn (inverseBranch (R (classical.fit T)) a) T (Ioo ℓ r) := by
  intro w hw
  have hnt : ¬Tie (R (classical.fit T)) w := by
    intro h
    rcases le_total w a with ha|ha
    · exact hw.1.ne' ((hl.unique w ⟨hl.cut.1.trans hw.1.le,ha⟩).mp h)
    exact hw.2.ne ((hr w ⟨ha,hw.2.le.trans hb⟩).mp h)
  have hd : BranchData (R (classical.fit T)) a w :=
    (le_total w a).elim (fun h => hl.higher w ⟨hw.1.le,h⟩) (fun h => ho w ⟨h,hw.2.le⟩)
  have hopt : Opt 0.04 (R (classical.fit T)) w (T w) := by
    rw [←show classical.k^2=0.04 by norm_num [classical]]
    exact (Remote.canonical_policy ht).opt w
  rcases lt_trichotomy (inverseBranch (R (classical.fit T)) a w) (T w) with h|h|h
  · exact (hnt ⟨_,_,h,hd.1,hopt⟩).elim
  · exact h
  exact (hnt ⟨_,_,h,hopt,hd.1⟩).elim

theorem stable_packet (ht : T ∈ classical.canonical)
    (hp : MainAndOuter (R (classical.fit T)) T) (hw : |a| ≤ 4)
    (hl : Junction (R (classical.fit T)) c a ℓ)
    (hr : Junction (R (classical.fit T)) a b r) : stableOn T ℓ r :=
  stable_of_regular (packet_regular hp hr.pair.1 hw hl hr) (packet_eq ht hl hr.cut.2 hr.unique hr.lower)

theorem stable_exterior (ht : T ∈ classical.canonical)
    (hl : Junction (R (classical.fit T)) c a ℓ)
    (hr : Geo.Exterior (R (classical.fit T)) T a b r)
    (hs : Regular (R (classical.fit T)) a ℓ r) : stableOn T ℓ r :=
  stable_of_regular hs (packet_eq ht hl
    (by linarith only [hr.distance.2,hr.spacing.1]) hr.unique hr.outgoing)


theorem stable_pair (ht : T ∈ classical.canonical)
    (hp : MainAndOuter (R (classical.fit T)) T) :
    ∃ d c a b l r y, |c| ≤ 4 ∧
      Junction (R (classical.fit T)) d c l ∧ Junction (R (classical.fit T)) c a r ∧
      Geo.Exterior (R (classical.fit T)) T a b y ∧
      stableOn T l r ∧ stableOn T r y ∧ Separated (R (classical.fit T)) c a r := by
  obtain ⟨c,a,b,_,r,y,hw,hj,he,_,hs,hsep⟩ := hp.2.2
  obtain ⟨d,l,_,_,hl,_,_⟩ := hp.1 c hj.pair.1 hw
  exact ⟨d,c,a,b,l,r,y,hw,hl,hj,he,stable_packet ht hp hw hl hj,
    stable_exterior ht hj he hs,hsep⟩

end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

section
/-! E.16 with the two actual cuts retained. The lower and upper bounds
are precisely the two fields in the definition of OneSided.LaterOnly
in V14SlopeThrough. The proof follows the actual tie along Chain. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Parameters Reference Transfer Central Local Local.Low Trace Gain
open Packet PacketEstimate Saving.Near Adjacent Adjacent.OneSided MatrixProof
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {T : ℝ → ℝ} {p q r x y z b c s : ℝ}

theorem later_encoded (T : ℝ → ℝ) :
    LaterPremise T =
      (∀ {ℓ a d z}, 6.45 ≤ ℓ → a ≤ 41 → IncomingData T (R (classical.fit T)) ℓ a →
       Step T (R (classical.fit T)) a d z →
       LowBound (classical.fit T) (arc T a d) ℓ (a+d) ∧
         HighBound (classical.fit T) (arc T a d) ℓ (a+d)) := rfl

/-- The unprojected version of EachRay. The bound on curvature is imposed
only along reached steps, exactly as in the published E.16 premise. -/
theorem positioned_later (ht : T ∈ classical.canonical)
    {n : ℕ} (H : Chain T (R (classical.fit T)) n b c)
    (hi : IncomingData T (R (classical.fit T)) r b)
    (hl : 6.45 ≤ r) (hv : 41 < c)
    (hc : ∀ {ℓ a d z}, 6.45 ≤ ℓ → a ≤ 41 → IncomingData T (R (classical.fit T)) ℓ a →
      Step T (R (classical.fit T)) a d z →
      LowBound (classical.fit T) (arc T a d) ℓ (a+d) ∧
        HighBound (classical.fit T) (arc T a d) ℓ (a+d))
    (p q : ℝ) (hx : b < q) (hw : q ≤ 41)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    ∃ a ∈ Ioo p q, 10.134 < a ∧ a ≤ 41 ∧ Center (R (classical.fit T)) a ∧
      EqOn (inverseBranch (R (classical.fit T)) a)
        (fun t => if t=q then leftSignal T q else T t) (Icc p q) ∧
      CompleteArc classical T a p q ∧
      BranchResult classical (classical.fit T) (inverseBranch (R (classical.fit T)) a) p q ∧
      4.6 < T q-leftSignal T q := by
  have hk : classical.k^2=0.04 := by norm_num [classical]
  obtain ⟨a,d,y,h₀,h₁,hi',hs,h₂⟩ := positioned_step ht H hi hl hv hx hw hp hq hn
  subst q
  obtain ⟨hLow,hHigh⟩ := hc h₀ h₁ hi' hs
  obtain ⟨he,h⟩ := OneSided.later_complete ht hk rfl hi' hs.reached h₀ hLow
  refine ⟨a,h.domain,hi'.first,h₁,hi'.center,he,h.opt,(h.complete_iff ht).mpr ?_,
    OneSided.later_jump ht hk rfl hi' hs.reached h₀ hLow hs.advance.1.le
      hs.incoming.jump hs.nextRisk.le⟩
  intro t ht'
  rw [he ht']
  exact hHigh t ht'

end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open PacketEstimate

def Reaches (T f : ℝ → ℝ) (a b r : ℝ) : Prop :=
  Saving.Entered f T a b r ∧ b ∈ Ioo (10.134:ℝ) 19.70 ∧
  IncomingData T f r b ∧
  (∃ n ≤ 8, ∃ v, Chain T f n b v ∧ 41 < v) ∧
  (∀ z ∈ Icc a 41, Center f z →
    (z=a ∧ Next f z b ∧ ExactlyTwo f z b r ∧ (∀ y ∈ Icc z b, Tie f y ↔ y=r)) ∨
    (b ≤ z ∧ ∃! w : ℝ × ℝ, Step T f z w.1 w.2))

def Passage (p : Parameters) (T : ℝ → ℝ) : Prop :=
  let f := R (p.fit T)
  ∃ x a b l r, |x| ≤ 4 ∧ Junction f x a l ∧ Exterior f T a b r ∧
    Regular f a l r ∧ PacketEstimate.Separated f x a l ∧ Reaches T f a b r

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate
end
end

section
/-!
The center of E.12 may sit to the left of zero. Inspect the preceding
junction as well. Uniqueness of the tie on each half-interval recovers
both endpoints of the actual open canonical cell.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Stability
open Parameters Reference Remote Trace Gain MatrixProof Local Local.Low Packet PacketEstimate
open Saving.Near Geo.OuterTrial.FineGate
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b c ℓ p q x y r : ℝ}

theorem passage_four (ht : T ∈ classical.canonical) (h : Passage classical T) : Four T := by
  obtain ⟨_,_,_,_,_,_,hj,hr,_,_,_,hb,hi,⟨_,_,_,H,hv⟩,_⟩ := h
  exact four ht hj hr hb.2 hi H hv

theorem anchored (ht : T ∈ classical.canonical)
    (hl : Junction (R (classical.fit T)) x a ℓ)
    (hr : a < r) (hb : r ≤ b)
    (hu : ∀ z ∈ Icc a b, Tie (R (classical.fit T)) z ↔ z=r)
    (hs : stableOn T ℓ r) (hw : q ∈ Ioc ℓ b)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    stableOn T p q := by
  have ha : ℓ < a := by linarith only [hl.right.1]
  have huniq (w : ℝ) (hw' : w ∈ Ioc ℓ b) (hx : Tie (R (classical.fit T)) w) : w=r := by
    rcases le_total w a with h|h
    · have he := (hl.unique w ⟨hl.cut.1.trans hw'.1.le,h⟩).mp hx
      exact (hw'.1.ne he.symm).elim
    exact (hu w ⟨h,hw'.2⟩).mp hx
  have he := huniq q hw (tie_of_jump ht hq)
  subst q
  have hj : ℓ ∈ jumps T := jump_of_tie ht ((hl.unique ℓ hl.cut).mpr rfl)
  have hp' : p=ℓ := by
    rcases lt_trichotomy p ℓ with h|h|h
    · exact (hn.2 ℓ ⟨h,ha.trans hr⟩ hj).elim
    · exact h
    exact (hn.1.ne (huniq p ⟨h,hn.1.le.trans hb⟩ (tie_of_jump ht hp))).elim
  rwa [hp']

theorem preceding (hc : MainAndOuter (R (classical.fit T)) T)
    (hw : |a| ≤ 4) (hj : Junction (R (classical.fit T)) a b r) :
    ∃ x l, Junction (R (classical.fit T)) x a l := by
  obtain ⟨x,l,_,_,h,_⟩ := hc.1 a hj.pair.1 hw
  exact ⟨x,l,h⟩

theorem central_arc (ht : T ∈ classical.canonical)
    (hc : MainAndOuter (R (classical.fit T)) T)
    (hw : |a| ≤ 4) (hj : Junction (R (classical.fit T)) a b r)
    (h : q ∈ Icc (0:ℝ) r) (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    stableOn T p q := by
  obtain ⟨x,l,h₁⟩ := preceding hc hw hj
  rcases lt_or_ge l q with hl|hl
  · exact anchored ht h₁ (by linarith only [hj.left.1]) hj.cut.2 hj.unique
      (stable_packet ht hc hw h₁ hj) ⟨hl,h.2.trans hj.cut.2⟩ hp hq hn
  have hx : |x| ≤ 4 := abs_le.mpr ⟨by linarith only [h.1,hl,h₁.left.2],
    h₁.pair.2.2.1.le.trans (abs_le.mp hw).2⟩
  obtain ⟨y,z,h₂⟩ := preceding hc hx h₁
  have hz : z<q := by linarith only [h.1,h₂.right.1,h₁.left.1,h₁.right.1,(abs_le.mp hw).2]
  exact anchored ht h₂ (by linarith only [h₁.left.1]) h₁.cut.2 h₁.unique
    (stable_packet ht hc hx h₂ h₁) ⟨hz,hl.trans h₁.cut.2⟩ hp hq hn

theorem initial (ht : T ∈ classical.canonical)
    (hc : MainAndOuter (R (classical.fit T)) T)
    (hw : |x| ≤ 4) (hj : Junction (R (classical.fit T)) x a ℓ)
    (hr : Geo.Exterior (R (classical.fit T)) T a b r)
    (hs : Regular (R (classical.fit T)) a ℓ r)
    (h : q ∈ Icc (0:ℝ) b) (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    stableOn T p q := by
  rcases le_or_gt q ℓ with hl|hl
  · exact central_arc ht hc hw hj ⟨h.1,hl⟩ hp hq hn
  exact anchored ht hj (by linarith only [hr.distance.1])
    (by linarith only [hr.distance.2,hr.spacing.1]) hr.unique
    (stable_exterior ht hj hr hs) ⟨hl,h.2⟩ hp hq hn

end Wits.Gaussian.V14.Inward.Reach.Joint.Stability
end
end

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate
open Parameters
def Orientations (p : Parameters) : Prop :=
  ∀ T ∈ p.canonical, Passage p T ∧
    ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧ Passage p U


end Wits.Gaussian.V14.Geo.OuterTrial.FineGate
namespace Wits.Gaussian.V14.Adjacent
open Parameters Trace Saving.Near
namespace OneSided
def LaterOnly (p : Parameters) (T : ℝ → ℝ) :=
  ∀ {ℓ a q b}, 6.45 ≤ ℓ → a ≤ 41 → IncomingData T (R (p.fit T)) ℓ a →
    Step T (R (p.fit T)) a q b →
    LowBound (p.fit T) (arc T a q) ℓ (a+q) ∧ HighBound (p.fit T) (arc T a q) ℓ (a+q)


end OneSided
end Wits.Gaussian.V14.Adjacent
end

section
/-! The realized interval from a downstream E.16 step has exactly the
given cuts. Convert the physical branch identity and the E.16 slope
bound to the new curvature threshold, without any grid side hypotheses. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Parameters Reference Transfer Central Local Local.Low Trace Gain
open Packet PacketEstimate Saving.Near MatrixProof Adjacent Adjacent.OneSided
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {T : ℝ → ℝ} {r b c : ℝ}

theorem stable_late_branch (ht : T ∈ classical.canonical)
    {n : ℕ} (H : Chain T (R (classical.fit T)) n b c)
    (hi : IncomingData T (R (classical.fit T)) r b) (hl : 6.45 ≤ r) (hv : 41 < c)
    (hc : LaterOnly classical T)
    (p q : ℝ) (hx : b < q) (hw : q ≤ 41)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    stableOn T p q := by
  obtain ⟨a,_,_,_,_,he,hc',hs,_⟩ :=
    positioned_later ht H hi hl hv hc p q hx hw hp hq hn
  apply stable_of_complete ht hc' hs
  intro t ht'
  exact (he (Ioo_subset_Icc_self ht')).trans (if_neg ht'.2.ne)

end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

section
/-! The premise on every actual canonical signal in E.10 is used also
on its reflected representative. E.12 and E.16 supply only their
existing central and reached-branch estimates. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Stability
open Parameters Reference Remote Trace Gain MatrixProof Local Local.Low Packet PacketEstimate
open Saving.Near Geo.OuterTrial.FineGate Adjacent.OneSided
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {p q θ : ℝ}

theorem positive (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : MainAndOuter (R (classical.fit T)) T)
    (he : LaterOnly classical T) (h₀ : q ∈ Icc (0:ℝ) 41)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    stableOn T p q := by
  obtain ⟨x,a,b,l,r,hw,hj,hr,hs,_,hen,_,hi,⟨_,_,_,H,hv⟩,_⟩ := h
  rcases le_or_gt q b with hq'|hq'
  · exact initial ht hc hw hj hr hs ⟨h₀.1,hq'⟩ hp hq hn
  have hl : 6.45 ≤ r := by linarith only [hr.start.1,hen.1.1]
  exact stable_late_branch ht H hi hl hv he p q hq' h₀.2 hp hq hn

theorem seven (h : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (i : Fin 13) (hl : 3 ≤ i.val) (hu : i.val ≤ 9) :
    stableOn T (grid ht θ i.castSucc) (grid ht θ i.succ) :=
  to_grid ht ho
    (fun V hV => passage_four hV (h V hV).1)
    (fun V hV _ _ => positive hV (h V hV).1 (hc V hV) (he V hV))
    i hl hu

end Wits.Gaussian.V14.Inward.Reach.Joint.Stability
end
end

section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof PacketEstimate Geo.OuterTrial.FineGate Adjacent.OneSided
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option Elab.async false
set_option autoImplicit false

theorem stable_at_grid (h : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    {T : ℝ → ℝ} {θ : ℝ} (ht : T ∈ classical.canonical) (ho : oriented T θ) :
    Stable T (grid ht θ) :=
  Stability.seven h hc he ht ho

theorem short_at_grid (h : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    {T : ℝ → ℝ} {θ : ℝ} (ht : T ∈ classical.canonical) (ho : oriented T θ) :
    Short T (grid ht θ) :=
  fun i hl hu => Or.inr (stable_at_grid h hc he ht ho i hl hu)

theorem checks_stable_iff (h : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    ChecksAt Stable ↔
      ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ → Sides T θ (grid ht θ) := by
  exact ⟨fun hs V hV t ho => (hs V hV t ho).1,
    fun hs V hV t ho => ⟨hs V hV t ho,stable_at_grid h hc he hV ho⟩⟩

end Wits.Gaussian.V14.InnerPaper.Near
end
end

section

/-! The last two intervals on a side. No positive-curvature, analytic,
or slope hypothesis is inserted in the six remaining comparisons. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Parameters Reference Remote Transfer Central Local Local.Low Trace Gain
open Packet PacketEstimate Saving.Near MatrixProof Geo.OuterTrial.FineGate
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
set_option Elab.async false
variable {T : ℝ → ℝ} {a s r A b : ℝ}

/-- The interval after the last jump uses only the incoming trace profile,
even if the next center is larger than 41. -/
theorem incoming_from_profile (ht : T ∈ classical.canonical)
    (hi : IncomingData T (R (classical.fit T)) r b)
    (hr : 20 ≤ r) (hD : 3.25 < T r-r) :
    ∀ x ∈ Ioc r (r+3.25), T x ≤ T r+0.074*(x-r) := by
  let G := inverseBranch (R (classical.fit T)) b
  have hb : T r < b := sub_pos.mp hi.offset.1
  obtain ⟨_,hprof⟩ := hi.profile
  have ha (y : ℝ) (hy : y ∈ Icc r b) :
      G y = T y ∧ AnalyticAt ℝ G y ∧ deriv G y < 0.074 := by
    obtain ⟨hy₁,_,hy₂⟩ := hprof.2.2.2.2.2.2.2.1 y hy
    rw [boundSlope,if_neg (by linarith only [hr,hb,hD] : ¬ b < 20)] at hy₂
    refine ⟨?_,hy₁,hy₂⟩
    rcases hy.1.eq_or_lt with h|h
    · subst y
      exact hprof.2.2.2.2.1
    have ho : Opt 0.04 (R (classical.fit T)) y (T y) := by
      rw [← show classical.k^2=0.04 by norm_num [classical]]
      exact (Remote.canonical_policy ht).opt y
    exact (physical_branch ht ((hprof.2.2.2.2.2.2.1 y ⟨h,hy.2⟩).2 _ ho) ho).1
  intro x hx
  have hxb : x ≤ b := by linarith only [hx.2,hD,hb]
  have hm : Icc r x ⊆ Icc r b := Icc_subset_Icc le_rfl hxb
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope G (deriv G) hx.1
    (fun y h => (ha y (hm h)).2.1.continuousAt.continuousWithinAt)
    (fun y h => (ha y (hm (Ioo_subset_Icc_self h))).2.1.differentiableAt.hasDerivAt)
  have hh := hz'.symm.trans_lt (ha z (hm (Ioo_subset_Icc_self hz))).2.2
  rw [div_lt_iff₀ (sub_pos.mpr hx.1),(ha x ⟨hx.1.le,hxb⟩).1,
    (ha r ⟨le_rfl,hx.1.le.trans hxb⟩).1] at hh
  linarith only [hh]

/-- The positional and mean comparisons still needed at the edge. -/
structure SideNumbers (V : ℝ → ℝ) (a s r A : ℝ) : Prop where
  previous : s ∈ Icc (31.90:ℝ) 32.04
  last : r ∈ Ioc (39.93:ℝ) 40.81
  gap : Outer.retainedLower s ≤ Outer.intervalMean classical V s r -
    Outer.intervalMean classical V a s
  offset : Outer.intervalMean classical V s r-s ≤ 4.15
  lo : A-0.57 ≤ V a
  hi : leftSignal V s ≤ A+0.57

theorem side_of_numbers (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : LaterPremise T)
    (ha : a ∈ jumps T) (hs : s ∈ jumps T) (hr : r ∈ jumps T)
    (h₁ : MatrixProof.Next T a s) (h₂ : MatrixProof.Next T s r)
    (d : SideNumbers T a s r A) :
    SideTests T a s r A ∧ 4.2 < T r-leftSignal T r := by
  obtain ⟨_,_,b,_,ℓ,_,_,he,_,_,hen,hb,hi,⟨_,_,_,H,hv⟩,_⟩ := h
  have hl : 6.45 ≤ ℓ := by linarith only [he.start.1,hen.1.1]
  have hbs : b < s := by linarith only [hb.2,d.previous.1]
  have hbr : b < r := hbs.trans h₂.1
  have h₀ : r ≤ 41 := by linarith only [d.last.2]
  have hs₁ := stable_late_branch ht H hi hl hv hc a s hbs (h₂.1.le.trans h₀) ha hs h₁
  have hs₂ := stable_late_branch ht H hi hl hv hc s r hbr h₀ hs hr h₂
  obtain ⟨_,_,_,_,_,_,hj,hj'⟩ := positioned_step ht H hi hl hv hbr h₀ hs hr h₂
  subst r
  exact ⟨⟨d.previous,d.last,hs₁,hs₂,d.gap,d.offset,d.lo,d.hi,Or.inr hj.incoming.jump.le,
    hj.nextRisk,incoming_from_profile ht hj.incoming (by linarith only [d.last.1])⟩,
    hj.incoming.jump⟩

end Wits.Gaussian.V14.Inward.Reach.Joint

end
end

section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference Trace Gain Inward.Reach.Joint MatrixProof Geo.OuterTrial.FineGate
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
set_option Elab.async false
variable {T : ℝ → ℝ} {a s r A : ℝ}

theorem endpoints_of_numbers (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : LaterPremise T)
    (ha : a ∈ jumps T) (hs : s ∈ jumps T) (hr : r ∈ jumps T)
    (h₁ : MatrixProof.Next T a s) (h₂ : MatrixProof.Next T s r)
    (d : SideNumbers T a s r A) : Endpoints T a s r A := by
  obtain ⟨hh,hj⟩ := side_of_numbers ht h hc ha hs hr h₁ h₂ d
  exact ⟨d.previous,d.last,fun _ => ⟨piece_branch ht h₁ hh.slope₁,
    piece_branch ht h₂ hh.slope₂⟩,d.gap,d.offset,d.lo,d.hi,hj.le,hh.risk,hh.incoming⟩

end Wits.Gaussian.V14.InnerPaper.Near

end
end

section

/-! Which early comparisons are still needed to fill Front and Sides?
These equivalences preserve the original fields and both quantifiers
on the possible long exits. -/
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
variable {T : ℝ → ℝ} {θ : ℝ}

theorem side_positions (ht : T ∈ classical.canonical) (ho : oriented T θ) (k : Bool) :
    fourth k (grid ht θ) ∈ jumps (sideLaw k T) ∧
    previous k (grid ht θ) ∈ jumps (sideLaw k T) ∧
    Outer.Debit.position k (grid ht θ) ∈ jumps (sideLaw k T) := by
  have hh (t : ℝ) (h : t ∈ jumps T) : -t ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht (side_valid ht false).1 (side_valid ht false).2,neg_neg]
  cases k
  · exact ⟨hh _ (grid_jump ht ho 3 (by decide) (by decide)),
      hh _ (grid_jump ht ho 2 (by decide) (by decide)),
      hh _ (grid_jump ht ho 1 (by decide) (by decide))⟩
  exact ⟨grid_jump ht ho 10 (by decide) (by decide),
    grid_jump ht ho 11 (by decide) (by decide),grid_jump ht ho 12 (by decide) (by decide)⟩

structure Comparisons (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) : Prop where
  close : |θ-pinned| ≤ 0.00026
  seven : ∀ i : Fin 14, 3 ≤ i.val → i.val ≤ 10 → i ≠ 7 →
    |c i-refcut θ i| ≤ Outer.Rows.coord (displacement i)
  tips : ∀ i : Fin 13, 3 ≤ i.val → i.val ≤ 9 →
    fixedCenter θ i-0.57 ≤ T (c i.castSucc) ∧
    leftSignal T (c i.succ) ≤ fixedCenter θ i+0.57
  outward : ∀ s, SideNumbers (sideLaw s T) (fourth s c) (previous s c)
    (Outer.Debit.position s c) (outgoing s θ)
  payment : 0 ≤ surplus θ c
  stop47 : slopeTest T θ c 47
  stop485 : slopeTest T θ c 48.5

theorem sides_iff_comparisons (h : Orientations classical)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (ht : T ∈ classical.canonical) (ho : oriented T θ) :
    Sides T θ (grid ht θ) ↔ Comparisons T θ (grid ht θ) := by
  constructor
  · intro d
    refine ⟨d.close,d.seven,d.tips,?_,d.payment,d.stop47,d.stop485⟩
    intro k
    have u := d.outward k
    exact ⟨u.previous,u.last,u.gap,u.offset,u.lo,u.hi⟩
  intro d
  refine ⟨d.close,d.seven,d.tips,?_,d.payment,d.stop47,d.stop485⟩
  intro k
  have hv := (side_valid ht k).1
  obtain ⟨ha,hs,hr⟩ := side_positions ht ho k
  obtain ⟨h₁,h₂⟩ := grid_out ht θ k
  exact endpoints_of_numbers hv (h _ hv).1 (he _ hv) ha hs hr h₁ h₂ (d.outward k)

theorem checks_iff_comparisons (h : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    ChecksAt Stable ↔
      ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ → Comparisons T θ (grid ht θ) := by
  rw [checks_stable_iff h hc he]
  exact ⟨fun g _ hV _ ho => (sides_iff_comparisons h he hV ho).mp (g _ hV _ ho),
    fun g _ hV _ ho => (sides_iff_comparisons h he hV ho).mpr (g _ hV _ ho)⟩


end Wits.Gaussian.V14.InnerPaper.Near

end
end

section

/-! The bound at the two prescribed stopping points is equivalent to
the common value comparison and the two directional slope comparisons. -/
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

structure Numerics (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) : Prop where
  close : |θ-pinned| ≤ 0.00026
  seven : ∀ i : Fin 14, 3 ≤ i.val → i.val ≤ 10 → i ≠ 7 →
    |c i-refcut θ i| ≤ Outer.Rows.coord (displacement i)
  tips : ∀ i : Fin 13, 3 ≤ i.val → i.val ≤ 9 →
    fixedCenter θ i-0.57 ≤ T (c i.castSucc) ∧
    leftSignal T (c i.succ) ≤ fixedCenter θ i+0.57
  outward : ∀ s, SideNumbers (sideLaw s T) (fourth s c) (previous s c)
    (Outer.Debit.position s c) (outgoing s θ)

theorem comparisons_iff_grams :
    Comparisons T θ c ↔ Numerics T θ c ∧
      gramBound classical T θ c 47 ∧ gramBound classical T θ c 48.5 := by
  rw [two_screen_iff]
  exact ⟨fun d => ⟨⟨d.close,d.seven,d.tips,d.outward⟩,d.payment,d.stop47,d.stop485⟩,
    fun ⟨d,hw,h₁,h₂⟩ => ⟨d.close,d.seven,d.tips,d.outward,hw,h₁,h₂⟩⟩

theorem checks_iff_grams (h : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    ChecksAt Stable ↔ ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ →
      Numerics T θ (grid ht θ) ∧ gramBound classical T θ (grid ht θ) 47 ∧
        gramBound classical T θ (grid ht θ) 48.5 := by
  rw [checks_iff_comparisons h hc he]
  exact ⟨fun g _ hV _ ho => comparisons_iff_grams.mp (g _ hV _ ho),
    fun g _ hV _ ho => comparisons_iff_grams.mpr (g _ hV _ ho)⟩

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
set_option maxHeartbeats 8000000
set_option maxRecDepth 26000
set_option Elab.async false
variable (h : Orientations classical)
  (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
  (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
  (hj : benchmark - Rule.centralOpt < 4.32112013e-23)
  (hp : PanelPrice)

include h hc he hj hp

theorem earlier_middle {T : ℝ → ℝ} {θ : ℝ} (ht : T ∈ classical.canonical)
    (ho : oriented T θ) (d : Comparisons T θ (grid ht θ)) :
    Earlier T θ (grid ht θ) (rayEnd T (grid ht θ)) ∧ Middle T (grid ht θ) := by
  have hs := (sides_iff_comparisons h he ht ho).mpr d
  exact ⟨start_from_tariff hj hp ht hs (short_at_grid h hc he ht ho),
    regular ht (stable_at_grid h hc he ht ho)⟩

variable (d : ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ → Comparisons T θ (grid ht θ))
  (b : ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ →
    (radius T θ (moves θ (grid ht θ)) ≤ 4.276e-11 → TwoPass.comparisons T row1) ∧
    (radius T θ (moves θ (grid ht θ)) ≤ 3.263e-12 → TwoPass.comparisons T row2))
include d b

theorem geometry_rows_from_comparisons : PriorGeometryAndRows := by
  intro S hs
  obtain ⟨T,ht,heq,r,hr⟩ := choose_side hs
  obtain ⟨a,m⟩ := earlier_middle h hc he hj hp ht hr (d T ht r hr)
  exact ⟨T,ht,heq,r,_,_,a,m,b T ht r hr⟩

end Wits.Gaussian.V14.InnerPaper.Near
end


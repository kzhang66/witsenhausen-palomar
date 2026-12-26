/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP57Board_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 MovingPanels
open Moving Moving.Matrix
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 34000
set_option Elab.async false
variable {p : Parameters} {θ t a : ℝ} {c : Cut → ℝ}

def velocity11 (θ : ℝ) (c : Cut → ℝ) := Moving.Matrix.coord lam (diffcut c θ)

/-- These are two finite sums using the common decomposed posterior.
    They do not involve an unknown integral or enclosure remainder. -/
structure DirectionalTotals (p : Parameters) (θ : ℝ) (c : Cut → ℝ) : Prop where
  panel : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t,
    form (MovingPanels.central panel_local_0) (vector θ c) ≤
    form (sumPanel p θ c t a) (velocity11 θ c)
  gram : ∀ a ∈ Icc (0:ℝ) 1,
    form (sumGram p θ c a) (velocity11 θ c) ≤
    form (MovingPanels.symmetric panel_local_0) (vector θ c)

/-- Only an unordered pair with nonzero product needs to be tested. -/
structure DirectionalRows (p : Parameters) (θ : ℝ) (c : Cut → ℝ) : Prop where
  panel : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t, ∀ i j : Fin 11, i ≤ j →
    ∀ z : ℝ, z = velocity11 θ c i*velocity11 θ c j → z ≠ 0 →
    MovingPanels.central panel_local_0 i j*|z| ≤ Moving.Matrix.avg (sumPanel p θ c t a) i j*z
  gram : ∀ a ∈ Icc (0:ℝ) 1, ∀ i j : Fin 11, i ≤ j →
    ∀ z : ℝ, z = velocity11 θ c i*velocity11 θ c j → z ≠ 0 →
    sumGram p θ c a i j*z ≤ MovingPanels.symmetric panel_local_0 i j*|z|

theorem average_swap (F : Fin 11 → Fin 11 → ℝ) (i j : Fin 11) :
    Moving.Matrix.avg F i j = Moving.Matrix.avg F j i := by
  rw [Moving.Matrix.avg,Moving.Matrix.avg,add_comm]

theorem central_swap (i j : Fin 11) :
    MovingPanels.central panel_local_0 i j = MovingPanels.central panel_local_0 j i := by
  simp only [MovingPanels.central]
  rw [add_comm (MovingPanels.signed _ i.val j.val),
      add_comm (MovingPanels.rad _ i.val j.val)]
  by_cases h : i.val = j.val
  · rw [if_pos h,if_pos h.symm]
  rw [if_neg h,if_neg (Ne.symm h)]

theorem symmetric_swap (i j : Fin 11) :
    MovingPanels.symmetric panel_local_0 i j = MovingPanels.symmetric panel_local_0 j i := by
  rw [MovingPanels.symmetric,MovingPanels.symmetric,max_comm]

theorem center_recovery (i j : Fin 11) :
    MovingPanels.central panel_local_0 i j =
      (if i = j then Moving.Matrix.avg (Moving.Matrix.center panel_local_0) i j else
        -max (Moving.Matrix.avg (Moving.Matrix.center panel_local_0) i j)
         (-(Moving.Matrix.avg (Moving.Matrix.center panel_local_0) i j))) - Moving.Matrix.avg radLocal i j := by
  have he := Moving.Matrix.central_eq panel_local_0 i j
  unfold MovingPanels.lower Moving.Matrix.avg Moving.Matrix.err at he
  unfold Moving.Matrix.avg radLocal
  linarith only [he]

theorem SignedRows.directional (h : SignedRows p θ c) : DirectionalRows p θ c := by
  constructor
  · intro t ht a ha i j _ z hz _
    rw [center_recovery i j]
    rcases le_or_gt 0 z with hp|hp
    · rw [abs_of_nonneg hp]
      apply mul_le_mul_of_nonneg_right _ hp
      have he : (if i = j then Moving.Matrix.avg (Moving.Matrix.center panel_local_0) i j else
          -max (Moving.Matrix.avg (Moving.Matrix.center panel_local_0) i j)
            (-(Moving.Matrix.avg (Moving.Matrix.center panel_local_0) i j))) ≤
          Moving.Matrix.avg (Moving.Matrix.center panel_local_0) i j := by
        split
        · exact le_rfl
        exact neg_le.mp (le_max_right _ _)
      refine le_trans (sub_le_sub he le_rfl) ?_
      unfold Moving.Matrix.avg
      linarith only [(h.panel t ht a ha i j).1,(h.panel t ht a ha j i).1]
    have hn : i ≠ j := by
      rintro rfl
      rw [hz] at hp
      exact not_lt_of_ge (mul_self_nonneg _) hp
    rw [if_neg hn,abs_of_neg hp,mul_neg,←neg_mul]
    apply mul_le_mul_of_nonpos_right _ hp.le
    have hm := le_max_left (Moving.Matrix.avg (Moving.Matrix.center panel_local_0) i j)
      (-(Moving.Matrix.avg (Moving.Matrix.center panel_local_0) i j))
    unfold Moving.Matrix.avg at hm ⊢
    linarith only [hm,(h.panel t ht a ha i j).2 hn,(h.panel t ht a ha j i).2 hn.symm]
  intro a ha i j hij z _ _
  have hu : gramLocal i j ≤ MovingPanels.symmetric panel_local_0 i j := by
    unfold gramLocal MovingPanels.symmetric
    exact div_le_div_of_nonneg_right ((Int.cast_le (R:=ℝ)).mpr (le_max_left _ _)) D_positive.le
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right
    (((h.gram a ha i j hij).trans (min_le_left _ _)).trans hu) (abs_nonneg _)))

theorem DirectionalRows.totals (h : DirectionalRows p θ c) : DirectionalTotals p θ c := by
  let x := velocity11 θ c
  have hx : vector θ c = fun i => |x i| := Moving.Matrix.coords lam_pos (diffcut c θ)
  constructor
  · intro t ht a ha
    rw [hx,←Moving.Matrix.symmetric_form (sumPanel p θ c t a)]
    change form _ (fun i => |x i|) ≤ form _ x
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [mul_assoc,mul_assoc,←abs_mul]
    by_cases hz : x i*x j=0
    · rw [hz,abs_zero,mul_zero,mul_zero]
    rcases le_total i j with hh|hh
    · exact h.panel t ht a ha i j hh _ rfl hz
    rw [central_swap i j,average_swap _ i j]
    exact h.panel t ht a ha j i hh _ (mul_comm _ _) hz
  intro a ha
  rw [hx]
  change form _ x ≤ form _ (fun i => |x i|)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc,mul_assoc,←abs_mul]
  by_cases hz : x i*x j=0
  · rw [hz,abs_zero,mul_zero,mul_zero]
  rcases le_total i j with hh|hh
  · exact h.gram a ha i j hh _ rfl hz
  rw [symmetric_swap i j,sumGram_swap _ _ _ _ i j]
  exact h.gram a ha j i hh _ (mul_comm _ _) hz

theorem form_error (x : Fin 11 → ℝ) (F G : Fin 11 → Fin 11 → ℝ)
    (h : ∀ i j, |F i j-G i j| ≤ 1e-25) :
    form F x ≤ form G x + form (fun _ _ => 1e-25) (fun i => |x i|) := by
  simp only [form,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hb := (le_abs_self ((F i j - G i j)*x i*x j))
  rw [abs_mul,abs_mul] at hb
  have hh := hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)) (abs_nonneg _))
  rw [sub_mul,sub_mul] at hh
  linarith only [hh]

theorem enclosure_from_totals (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (h : DirectionalTotals p θ c) : Enclosure p θ c := by
  let A : Fin 13 → Fin 11 → ℝ := Zone.qentry panel_local_0
  let C := state θ c
  let x := velocity11 θ c
  have hx : vector θ c = fun i => |x i| := Moving.Matrix.coords lam_pos (diffcut c θ)
  have hw := physical_widths (hθ.trans (by norm_num)) hc
  have r := physical_grid hθ hc
  have hq := physical_velocity θ c
  constructor
  · intro t ht a ha
    have ht' := Ioo_subset_Icc_self ht
    have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.1.le,(ha.2.trans ht.2).le⟩
    have hg := physical_analytic hp hθ hc ht' ha'
    have hcol : Columns C t (qcol A lam) := fun r k => constant_column _ _ (physical_coefficients k r)
    have he : ∀ i j, |sumPanel p θ c t a i j - mixed p C longSel A lam t a i j| ≤ 1e-25 := by
      intro i j
      rw [abs_sub_comm]
      unfold mixed sumPanel
      rw [add_sub_add_right_eq_sub]
      exact pair_rule (by decide) (fun k => (hw.moved ht' k).1) (from_columns hp hw ht' hcol hg) i j
    have hv := (h.panel t ht a ha).trans (form_error x _ _ he)
    rw [hx] at hv
    rw [K,Moving.Matrix.mixed_eq hp r ha' lam_pos hq,B,hx]
    change form (MovingPanels.lower panel_local_0) (fun i => |x i|) ≤ form (mixed p C longSel A lam t a) x
    simp only [form,MovingPanels.lower,sub_mul,Finset.sum_sub_distrib]
    exact sub_le_iff_le_add.mpr hv
  intro a ha
  have ht : (1:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hg := physical_analytic hp hθ hc ht ha
  have he : ∀ i j, |squares p C longSel A lam 1 a i j - sumGram p θ c a i j| ≤ 1e-25 :=
    fun i j => pair_rule (by decide) (fun k => (hw.moved ht k).1) (from_columns hp hw ht hg hg) i j
  have hv := (form_error x _ _ he).trans (add_le_add (h.gram a ha) le_rfl)
  rw [hx] at hv
  rw [normG,Moving.Matrix.square_eq hp r ha lam_pos hq ht,M,hx]
  change form (squares p C longSel A lam 1 a) x ≤ form (MovingPanels.upper panel_local_0) (fun i => |x i|)
  simp only [form,MovingPanels.upper,add_mul,Finset.sum_add_distrib]
  exact hv

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 MovingPanels
open Moving Moving.Matrix
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 34000
set_option Elab.async false
variable {p : Parameters} {θ t a : ℝ} {c : Cut → ℝ}

def sampledProduct (p : Parameters) (C : Fin 13 → V13.Flow.Cell) (t : ℝ)
    (U V : V13.Flow.Rows 12) :=
  ∑ b : Site 12, U (ix b).1 (Moving.Matrix.location C t b) * Moving.Matrix.mass p C t b *
    V (ix b).1 (Moving.Matrix.location C t b)

theorem sampled_pair (p : Parameters) (C : Fin 13 → V13.Flow.Cell) (t : ℝ)
    (U V : Fin 11 → V13.Flow.Rows 12) (x : Fin 11 → ℝ) :
    form (mixedSum (Moving.Matrix.mass p C t) (samples C t U) (samples C t V)) x =
    sampledProduct p C t (Moving.Matrix.mix U x) (Moving.Matrix.mix V x) := by
  let Z (i j : Fin 11) (b : Site 12) :=
    Moving.Matrix.mass p C t b * samples C t V b j * samples C t U b i * x i * x j
  calc
    _ = ∑ i, ∑ j, ∑ b, Z i j b := by simp only [form,mixedSum,Finset.sum_mul,Z]
    _ = ∑ i, ∑ b, ∑ j, Z i j b := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ i, ∑ j, Z i j b := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold Moving.Matrix.mix
      rw [Finset.sum_mul,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold Z samples
      ring

def fieldProduct (p : Parameters) (θ : ℝ) (c : Cut → ℝ) (t a : ℝ) :=
  let C := state θ c
  sampledProduct p C t (V13.Flow.fieldQ C) (V13.Flow.gfield C (dens p) 0.04 a) +
    ∑ k : Fin 12, V13.Flow.atCut C (dens p) t k * V13.Flow.bCut C (dens p) 0.04 a k

def fieldSquare (p : Parameters) (θ : ℝ) (c : Cut → ℝ) (a : ℝ) :=
  let C := state θ c
  let G := V13.Flow.gfield C (dens p) 0.04 a
  sampledProduct p C 1 G G

theorem product_exact (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (ha : a ∈ Icc (0:ℝ) 1) (t : ℝ) :
    fieldProduct p θ c t a = form (sumPanel p θ c t a) (velocity11 θ c) := by
  have r := physical_grid hθ hc
  have hq := physical_velocity θ c
  unfold fieldProduct
  dsimp only
  rw [q_expand _ lam_pos hq,g_expand hp r ha lam_pos hq,←sampled_pair,
    cut_expand hp r ha lam_pos hq]
  simp only [form,sumPanel,velocity11,add_mul,Finset.sum_add_distrib]

theorem square_exact (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (ha : a ∈ Icc (0:ℝ) 1) :
    fieldSquare p θ c a = form (sumGram p θ c a) (velocity11 θ c) := by
  unfold fieldSquare
  dsimp only
  rw [g_expand hp (physical_grid hθ hc) ha lam_pos (physical_velocity θ c),←sampled_pair]
  rfl

structure DirectTests (p : Parameters) (θ : ℝ) (c : Cut → ℝ) : Prop where
  panel : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t,
    form (MovingPanels.central panel_local_0) (vector θ c) ≤ fieldProduct p θ c t a
  gram : ∀ a ∈ Icc (0:ℝ) 1,
    fieldSquare p θ c a ≤ form (MovingPanels.symmetric panel_local_0) (vector θ c)

theorem direct_iff (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) :
    DirectTests p θ c ↔ DirectionalTotals p θ c := by
  constructor
  · intro h
    constructor
    · intro t ht a ha
      rw [←product_exact hp hθ hc ⟨ha.1.le,(ha.2.trans ht.2).le⟩]
      exact h.panel t ht a ha
    intro a ha
    rw [←square_exact hp hθ hc ha]
    exact h.gram a ha
  intro h
  constructor
  · intro t ht a ha
    rw [product_exact hp hθ hc ⟨ha.1.le,(ha.2.trans ht.2).le⟩]
    exact h.panel t ht a ha
  intro a ha
  rw [square_exact hp hθ hc ha]
  exact h.gram a ha

theorem enclosure_direct (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (h : DirectTests p θ c) : Enclosure p θ c :=
  enclosure_from_totals hp hθ hc ((direct_iff hp hθ hc).mp h)

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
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
variable {S h : ℝ → ℝ}

open V13.FixedPath.WideSample


end Wits.Gaussian.V14.Inward.Jumps
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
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
variable {S h : ℝ → ℝ}

open V13.FixedPath.WideSample


end Wits.Gaussian.V14.Inward.Jumps
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 MovingPanels
open Moving Moving.Matrix
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 26000
set_option Elab.async false
variable {p : Parameters} {θ a t : ℝ} {c : Cut → ℝ}

/-- Only interior rational times are necessary, even for the terminal
    Gram inequality, where the original conclusion includes both ends. -/
structure RationalTime (p : Parameters) (θ : ℝ) (c : Cut → ℝ) : Prop where
  panel : ∀ t : ℚ, (t : ℝ) ∈ Ioo (0:ℝ) 1 → ∀ a : ℚ, (a : ℝ) ∈ Ioo (0:ℝ) t →
    form (MovingPanels.central panel_local_0) (vector θ c) ≤ fieldProduct p θ c t a
  gram : ∀ a : ℚ, (a : ℝ) ∈ Ioo (0:ℝ) 1 →
    fieldSquare p θ c a ≤ form (MovingPanels.symmetric panel_local_0) (vector θ c)

theorem test_between {x l r : ℝ} {f : ℝ → ℝ} (hx : x ∈ Icc l r)
    (hlr : l < r) (hf : ContinuousAt f x)
    (h : ∀ q : ℚ, (q : ℝ) ∈ Ioo l r → 0 ≤ f q) : 0 ≤ f x := by
  by_contra! hn
  obtain ⟨δ,hd,he⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (gt_mem_nhds hn))
  have hb : max l (x-δ) < min r (x+δ) :=
    max_lt (lt_min hlr (by linarith only [hd,hx.1]))
      (lt_min (by linarith only [hd,hx.2]) (by linarith only [hd]))
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hb
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hq
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hq'
  exact not_lt_of_ge (h q ⟨h₁,h₃⟩) (he (show (q:ℝ) ∈ Metric.ball x δ by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [h₂,h₄]))

theorem sum_time {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i, ContinuousAt (f i) a) :
    ContinuousAt (fun t => ∑ i ∈ s, f i t) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem rate_time (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (ha : a ∈ Icc (0:ℝ) 1)
    (i : Cell) (x : ℝ) :
    ContinuousAt (fun s => V13.Flow.gfield (state θ c) (dens p) 0.04 s i x) a := by
  have g := physical_grid hθ hc
  exact ContinuousAt.comp
    (g:=fun z : ℝ × ℝ => V13.Flow.gfield (state θ c) (dens p) 0.04 z.1 i z.2)
    (f:=fun s => (s,x))
    (V13.Flow.g_joint g.join (continuous_dens hp)
      (fun _ => gaussianPDFReal_pos _ _ _ p.Vpos) (g.ordered a ha) g.smooth 0.04 i x)
    (by fun_prop)

theorem square_time (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (ha : a ∈ Icc (0:ℝ) 1) :
    ContinuousAt (fieldSquare p θ c) a := by
  unfold fieldSquare sampledProduct
  refine sum_time _ _ fun b => ?_
  exact ((rate_time hp hθ hc ha _ _).mul continuousAt_const).mul
    (rate_time hp hθ hc ha _ _)

theorem product_rate_time (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (ha : a ∈ Icc (0:ℝ) 1) (t : ℝ) :
    ContinuousAt (fieldProduct p θ c t) a := by
  have g := physical_grid hθ hc
  unfold fieldProduct sampledProduct
  apply ContinuousAt.add
  · refine sum_time _ _ fun b => ?_
    exact continuousAt_const.mul (rate_time hp hθ hc ha _ _)
  refine sum_time _ _ fun k => ?_
  exact continuousAt_const.mul (V13.Flow.continuous_jump_rate g.join
    (continuous_dens hp) (fun _ => gaussianPDFReal_pos _ _ _ p.Vpos)
    (g.ordered a ha) g.smooth 0.04 k)

theorem product_source_time (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (ha : a ∈ Icc (0:ℝ) 1) :
    Continuous (fun u => fieldProduct p θ c u a) := by
  have g := physical_grid hθ hc
  have hf := continuous_dens hp
  have hg := V13.Flow.rate_cont g.join hf (fun _ => gaussianPDFReal_pos _ _ _ p.Vpos)
    (g.ordered a ha) g.smooth 0.04
  have hl (i : Cell) : Continuous (fun s => V13.Flow.left (state θ c i) s) := by
    unfold V13.Flow.left V13.Flow.cut
    fun_prop
  have hr (i : Cell) : Continuous (fun s => V13.Flow.right (state θ c i) s) := by
    unfold V13.Flow.right V13.Flow.cut
    fun_prop
  have dx (i : Cell) : Continuous (fun s => Moving.Matrix.span
      (V13.Flow.left (state θ c i) s) (V13.Flow.right (state θ c i) s)) :=
    ((hr i).sub (hl i)).div_const _
  have hx (b : Site 12) : Continuous (fun s => Moving.Matrix.location (state θ c) s b) :=
    ((dx _).mul continuous_const).add (((hl _).add (hr _)).div_const _)
  have hm (b : Site 12) : Continuous (fun s => Moving.Matrix.mass p (state θ c) s b) :=
    (continuous_const.mul (dx _)).mul (hf.comp (hx b))
  simp only [fieldProduct,sampledProduct,V13.Flow.fieldQ,V13.Flow.atCut]
  apply Continuous.add
  · refine continuous_finsetSum _ fun b _ => ?_
    exact (continuous_const.mul (hm b)).mul ((hg (ix b).1).comp (hx b))
  refine continuous_finsetSum _ fun k _ => ?_
  exact ((hf.comp (hl k.succ)).mul continuous_const).mul continuous_const

theorem rational_time_iff (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) : RationalTime p θ c ↔ DirectTests p θ c := by
  constructor
  · intro h
    constructor
    · intro t ht a ha
      have hh : a ∈ Icc (0:ℝ) 1 := ⟨ha.1.le,(ha.2.trans ht.2).le⟩
      refine sub_nonneg.mp (test_between (f:=fun s => fieldProduct p θ c s a -
          form (MovingPanels.central panel_local_0) (vector θ c))
        (show t ∈ Icc a (1:ℝ) from ⟨ha.2.le,ht.2.le⟩)
        (ha.2.trans ht.2) ((product_source_time hp hθ hc hh).continuousAt.sub
          continuousAt_const) ?_)
      intro q hq
      exact test_between (f:=fun s => fieldProduct p θ c q s -
          form (MovingPanels.central panel_local_0) (vector θ c))
        (show a ∈ Icc (0:ℝ) q from ⟨ha.1.le,hq.1.le⟩)
        (ha.1.trans hq.1) ((product_rate_time hp hθ hc hh q).sub continuousAt_const)
        (fun r hr => sub_nonneg.mpr (h.panel q ⟨ha.1.trans hq.1,hq.2⟩ r hr))
    intro a ha
    exact sub_nonneg.mp (test_between (f:=fun z =>
        form (MovingPanels.symmetric panel_local_0) (vector θ c) - fieldSquare p θ c z) ha zero_lt_one
      (continuousAt_const.sub (square_time hp hθ hc ha))
      (fun q hq => sub_nonneg.mpr (h.gram q hq)))
  intro h
  exact ⟨fun _ ht _ ha => h.panel _ ht _ ha,fun _ ha => h.gram _ (Ioo_subset_Icc_self ha)⟩

theorem enclosure_rational_time (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (h : RationalTime p θ c) : Enclosure p θ c :=
  enclosure_direct hp hθ hc ((rational_time_iff hp hθ hc).mp h)

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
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
variable {S h : ℝ → ℝ}

open V13.FixedPath.WideSample


end Wits.Gaussian.V14.Inward.Jumps
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 MovingPanels
open Moving Moving.Matrix
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
set_option Elab.async false
variable {p : Parameters} {θ t a b : ℝ} {c : Cut → ℝ}

def motionCost (p : Parameters) (θ : ℝ) (c : Cut → ℝ) :=
  0.020*(part p θ c false)^2 + 0.063*(part p θ c true)^2

def quadratureCost (θ : ℝ) (c : Cut → ℝ) := form (fun _ _ => 1e-25) (vector θ c)

/-- The three time parameters are independent except for 0 < a < t < 1.
    The source sample for the square is always taken on the final cells. -/
def ScalarMotion (p : Parameters) (θ : ℝ) (c : Cut → ℝ) :=
  ∀ t : ℚ, (t:ℝ) ∈ Ioo (0:ℝ) 1 → ∀ a : ℚ, (a:ℝ) ∈ Ioo (0:ℝ) t →
    ∀ b : ℚ, (b:ℝ) ∈ Ioo (0:ℝ) 1 →
      motionCost p θ c + (fieldSquare p θ c b + quadratureCost θ c)/0.032 +
        quadratureCost θ c ≤ fieldProduct p θ c t a

theorem direct_motion (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026) (h : DirectTests p θ c) :
    ScalarMotion p θ c := by
  intro t ht a ha b hb
  have hh := local_base hp hθ c
  have hm := h.gram _ (Ioo_subset_Icc_self hb)
  have hk := h.panel _ ht _ ha
  have hm' : fieldSquare p θ c b + quadratureCost θ c ≤ M θ c := by
    simp only [quadratureCost,M,form,MovingPanels.upper,add_mul,Finset.sum_add_distrib]
    exact add_le_add hm le_rfl
  have hk' : B θ c + quadratureCost θ c ≤ fieldProduct p θ c t a := by
    simp only [quadratureCost,B,form,MovingPanels.lower,sub_mul,Finset.sum_sub_distrib,sub_add_cancel]
    exact hk
  unfold motionCost
  have hz := div_le_div_of_nonneg_right hm' (by norm_num : (0:ℝ) ≤ 0.032)
  have hq := (add_le_add hh hz).trans (sub_add_cancel _ _).le
  exact (add_le_add hq le_rfl).trans hk'

theorem motion_time (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (h : ScalarMotion p θ c) (ht : t ∈ Ioo (0:ℝ) 1)
    (ha : a ∈ Ioo (0:ℝ) t) (hb : b ∈ Icc (0:ℝ) 1) :
    motionCost p θ c + (fieldSquare p θ c b + quadratureCost θ c)/0.032 +
        quadratureCost θ c ≤ fieldProduct p θ c t a := by
  have hh : a ∈ Icc (0:ℝ) 1 := ⟨ha.1.le,(ha.2.trans ht.2).le⟩
  let C (z : ℝ) := motionCost p θ c +
    (fieldSquare p θ c z + quadratureCost θ c)/0.032 + quadratureCost θ c
  have hC : ContinuousAt C b :=
    (continuousAt_const.add (((square_time hp hθ hc hb).add continuousAt_const).div_const _)).add continuousAt_const
  refine sub_nonneg.mp (test_between (f:=fun s => fieldProduct p θ c s a - C b)
    (show t ∈ Icc a (1:ℝ) from ⟨ha.2.le,ht.2.le⟩)
    (ha.2.trans ht.2) ((product_source_time hp hθ hc hh).continuousAt.sub continuousAt_const) ?_)
  intro q hq
  refine test_between (f:=fun s => fieldProduct p θ c q s - C b)
    (show a ∈ Icc (0:ℝ) q from ⟨ha.1.le,hq.1.le⟩)
    (ha.1.trans hq.1) ((product_rate_time hp hθ hc hh q).sub continuousAt_const) ?_
  intro r hr
  exact test_between (f:=fun z => fieldProduct p θ c q r - C z) hb zero_lt_one
    (continuousAt_const.sub hC) fun z hz => sub_nonneg.mpr
      (h q ⟨ha.1.trans hq.1,hq.2⟩ r hr z hz)

structure MotionBounds (p : Parameters) (θ : ℝ) (c : Cut → ℝ) (d : ℝ) : Prop where
  lower : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t,
    motionCost p θ c + d/0.032 ≤ K p θ c t a
  upper : ∀ a ∈ Icc (0:ℝ) 1, normG p θ c a ^ 2 ≤ d

theorem source_remainders (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) :
    (∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t,
      fieldProduct p θ c t a ≤ K p θ c t a + quadratureCost θ c) ∧
    (∀ a ∈ Icc (0:ℝ) 1, normG p θ c a ^ 2 ≤ fieldSquare p θ c a + quadratureCost θ c) := by
  let A : Fin 13 → Fin 11 → ℝ := Zone.qentry panel_local_0
  let C := state θ c
  let x := velocity11 θ c
  have hx : vector θ c = fun i => |x i| := Moving.Matrix.coords lam_pos (diffcut c θ)
  have hw := physical_widths (hθ.trans (by norm_num)) hc
  have r := physical_grid hθ hc
  have hq := physical_velocity θ c
  constructor
  · intro t ht a ha
    have ht' := Ioo_subset_Icc_self ht
    have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.1.le,(ha.2.trans ht.2).le⟩
    have hg := physical_analytic hp hθ hc ht' ha'
    have hcol : Columns C t (qcol A lam) := fun r k => constant_column _ _ (physical_coefficients k r)
    have he : ∀ i j, |sumPanel p θ c t a i j - mixed p C longSel A lam t a i j| ≤ 1e-25 := by
      intro i j
      rw [abs_sub_comm]
      unfold mixed sumPanel
      rw [add_sub_add_right_eq_sub]
      exact pair_rule (by decide) (fun k => (hw.moved ht' k).1) (from_columns hp hw ht' hcol hg) i j
    rw [product_exact hp hθ hc ha',K,Moving.Matrix.mixed_eq hp r ha' lam_pos hq,quadratureCost,hx]
    exact form_error x _ _ he
  intro a ha
  have ht : (1:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hg := physical_analytic hp hθ hc ht ha
  have he : ∀ i j, |squares p C longSel A lam 1 a i j - sumGram p θ c a i j| ≤ 1e-25 :=
    fun i j => pair_rule (by decide) (fun k => (hw.moved ht k).1) (from_columns hp hw ht hg hg) i j
  rw [square_exact hp hθ hc ha,normG,Moving.Matrix.square_eq hp r ha lam_pos hq ht,quadratureCost,hx]
  exact form_error x _ _ he

theorem motion_bounds (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (h : ScalarMotion p θ c) : ∃ d, MotionBounds p θ c d := by
  have hf : ContinuousOn (fieldSquare p θ c) (Icc (0:ℝ) 1) :=
    fun _ ha => (square_time hp hθ hc ha).continuousWithinAt
  obtain ⟨b,hb,hs⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hf
  obtain ⟨hk,hm⟩ := source_remainders hp hθ hc
  refine ⟨fieldSquare p θ c b + quadratureCost θ c,?_,?_⟩
  · intro t ht a ha
    exact le_of_add_le_add_right ((motion_time hp hθ hc h ht ha hb).trans (hk t ht a ha))
  intro a ha
  exact (hm a ha).trans (add_le_add (hs ha) le_rfl)

variable {d : ℝ}

theorem value_from_motion (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (hr : Residual p θ c) (he : MotionBounds p θ c d) :
    rowValue p θ+(motionCost p θ c + d/0.032)-5.6*tolerance p θ c*V p θ c-1.5*1e-14*V p θ c ≤
      fittedJ (restricted p) 0.04 (anchorSignal θ c) := by
  refine Weighted.integrated_price hp hθ hc (Z p θ c) (K p θ c)
    (difference p θ (refcut θ) 0) hr.cuts
    (fun t _ _ ha => mixed_derivative hp hθ hc t ha) he.lower ?_ (J p θ c)
    (fun _ ht => fitted_agrees p hθ hc ht) (fun _ ht => price_derivative hp hθ hc ht)
  intro t ht
  have hh := Ioo_subset_Icc_self ht
  have hs := hr.extension t hh
  rw [mixed_initial hθ hc hh hs,mixedPrice,diff_zero p θ c]
  exact add_le_add (initial_inner hp hθ hc hh hr.nominal hs) le_rfl

theorem gradient_from_motion (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (hr : Residual p θ c) (he : MotionBounds p θ c d) :
    scoreNorm p θ c ≤ tolerance p θ c + Real.sqrt (d) := by
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hs := hr.extension 1 h1
  have h0 : V13.Flow.fieldNorm (state θ c) (dens p) 1 (V13.Flow.Gfield (state θ c) (dens p) 0.04 0)
      ≤ tolerance p θ c := by
    rw [gradient_norm p hθ hc h1 (by norm_num) (sample_lp hc hs)]
    exact Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg _,(initial_row hp hθ hc h1 hr.nominal hs).cap⟩
  have hh := V13.Flow.terminal_norm (join hc) (continuous_dens hp)
    (fun x => gaussianPDFReal_pos _ _ _ p.Vpos) (fun _ ha => separated hθ hc ha)
    (fun i => smooth_polynomial θ i) 0.04 h0
    (d:=Real.sqrt (d)) (fun a ha => le_trans (le_abs_self (normG p θ c a))
      ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt (he.upper a ha))))
  have hi : MemLp (sample p θ c 1 1) 2 (restricted p) := by
    rw [endpoint];exact score_lp p θ c
  rw [gradient_norm p hθ hc h1 h1 hi,endpoint] at hh
  exact hh

theorem payment_from_motion (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (hr : Residual p θ c) (he : MotionBounds p θ c d) :
    required p θ c ≤ available p θ c := by
  have hj := value_from_motion hp hθ hc hr he
  have hs := gradient_from_motion hp hθ hc hr he
  have hl : max (scoreNorm p θ c - tolerance p θ c) 0 ≤ Real.sqrt (d) :=
    max_le (by linarith only [hs]) (Real.sqrt_nonneg _)
  have hM := (sq_nonneg _).trans (he.upper 0 (by norm_num))
  have hu := pow_le_pow_left₀ (le_max_right _ _) hl 2
  rw [Real.sq_sqrt hM] at hu
  unfold motionCost at hj
  simp only [required,available]
  unfold tolerance at hu hj
  apply le_trans (div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 0.032))
  linarith only [hu,hj]


theorem scalar_motion (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (hr : Residual p θ c)
    (h : (∃ i, diffcut c θ i ≠ 0) → ScalarMotion p θ c) :
    required p θ c ≤ available p θ c := by
  by_cases hv : ∃ i, diffcut c θ i ≠ 0
  · obtain ⟨_,hb⟩ := motion_bounds hp hθ hc (h hv)
    exact payment_from_motion hp hθ hc hr hb
  apply scalar_certificate hp hθ hc hr
  exact enclosure_of_nonzero hc fun e => (hv e).elim

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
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
variable {S h : ℝ → ℝ}

open V13.FixedPath.WideSample


end Wits.Gaussian.V14.Inward.Jumps
end

noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Rows.Thirteen
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option Elab.async false




end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell.MotionScale
open Parameters Central Rows Rows.Thirteen Local13 MovingPanels
set_option maxHeartbeats 35000000
set_option maxRecDepth 45000
set_option Elab.async false

variable {p : Parameters} {θ : ℝ}

theorem highTests : ∀ i : Fin 11, 0 ≤ Lift13.floorD i ∧
    50000000*(unitsH:ℤ)*(rawScale i)^2 <
      112*39894*Lift13.floorD i*MovingPanels.D^2 := by decide +kernel

theorem scale_upper (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.003) (i : Fin 11) :
    (lam i)^2 < 1.12*dens p (refcut θ (free i)) := by
  have hf := (Int.cast_le (R:=ℝ)).mpr (highTests i).1
  have he := (Int.cast_lt (R:=ℝ)).mpr (highTests i).2
  push_cast at hf he
  have hh : 0.39894/5 ≤ dens p 0 := by
    rw [dens_eq hp,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,Real.exp_zero,mul_one]
    linarith only [Gap.Lift.normal_low]
  have hd : 0 < (MovingPanels.D:ℝ) := D_positive
  have hu : 0 < (unitsH:ℝ) := units_positive
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (Lift13.priced hp hθ i) (by norm_num))
  unfold massUnit
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hh hu.le) hf) (by norm_num))
  rw [lam,div_pow,div_mul_eq_mul_div,←mul_div_assoc,div_lt_div_iff₀ (by positivity) hu]
  linarith only [he]

end Wits.Gaussian.V14.Outer.Debit.Common.Shell.MotionScale
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 MovingPanels
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option Elab.async false
variable {p : Parameters} {θ : ℝ} {c : Cut → ℝ}

/-- This test has no table entries and no matrix or complex-analytic
    quantities. Only the three time parameters are rational. -/
def MotionTest (p : Parameters) (θ : ℝ) (c : Cut → ℝ) :=
  ∀ t : ℚ, (t:ℝ) ∈ Ioo (0:ℝ) 1 → ∀ a : ℚ, (a:ℝ) ∈ Ioo (0:ℝ) t →
    ∀ b : ℚ, (b:ℝ) ∈ Ioo (0:ℝ) 1 →
      0.021*(part p θ c false)^2 + 0.064*(part p θ c true)^2 +
        31.25*fieldSquare p θ c b ≤ fieldProduct p θ c t a

theorem total_quadrature (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026) (c : Cut → ℝ) :
    32.25*quadratureCost θ c ≤ 4e-23*(V p θ c)^2 := by
  have hu : (∑ i, (vector θ c i)^2) ≤ 1.12*(V p θ c)^2 := by
    rw [←split_energy,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [vector,magnitude,mul_pow,sq_abs,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (MotionScale.scale_upper hp (hθ.trans (by norm_num)) i).le
      (sq_nonneg _)
  have hc : (∑ i, vector θ c i)^2 ≤ 11*(∑ i, (vector θ c i)^2) := by
    simpa using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 11 => (1:ℝ)) (vector θ c))
  have he : quadratureCost θ c = 1e-25*(∑ i, vector θ c i)^2 := by
    simp only [quadratureCost,form,pow_two,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm
  rw [he]
  linarith only [hu,hc,sq_nonneg (V p θ c)]

theorem motion_test_suffices (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (h : MotionTest p θ c) : ScalarMotion p θ c := by
  intro t ht a ha b hb
  have he : (V p θ c)^2 = (part p θ c false)^2+(part p θ c true)^2 :=
    Real.sq_sqrt (by positivity)
  have hh := total_quadrature hp hθ c
  rw [he] at hh
  unfold motionCost
  have htst := h t ht a ha b hb
  norm_num at htst hh ⊢
  linarith only [hh,htst,sq_nonneg (part p θ c false),sq_nonneg (part p θ c true)]

theorem direct_to_motion_test (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (h : DirectTests p θ c) : MotionTest p θ c := by
  intro t ht a ha b hb
  have hh := local_strong hp hθ c
  have hm := h.gram _ (Ioo_subset_Icc_self hb)
  have hk := h.panel _ ht _ ha
  have hm' : fieldSquare p θ c b + quadratureCost θ c ≤ M θ c := by
    simp only [quadratureCost,M,form,MovingPanels.upper,add_mul,Finset.sum_add_distrib]
    exact add_le_add hm le_rfl
  have hk' : B θ c + quadratureCost θ c ≤ fieldProduct p θ c t a := by
    simp only [quadratureCost,B,form,MovingPanels.lower,sub_mul,Finset.sum_sub_distrib,sub_add_cancel]
    exact hk
  have he : 0 ≤ quadratureCost θ c := by
    unfold quadratureCost form
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1e-25)
      (mul_nonneg (lam_pos i).le (abs_nonneg _))) (mul_nonneg (lam_pos j).le (abs_nonneg _))
  have hM : 0 ≤ M θ c := by
    -- the matrix upper bound comes from the exact squared norm
    have hh' := (enclosure_direct hp hθ hc h).upper (b:ℝ) (Ioo_subset_Icc_self hb)
    exact (sq_nonneg _).trans hh'
  norm_num at hh ⊢
  linarith only [hh,hm',hk',he,hM,sq_nonneg (part p θ c false),sq_nonneg (part p θ c true)]

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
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

open V13.FixedPath.WideSample


end Wits.Gaussian.V14.Inward.Jumps
end

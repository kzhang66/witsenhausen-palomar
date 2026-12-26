/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SplitPrice

@[expose] public section

/-! E.18 split, part 2: the residual rows, with free tolerances.
`Rows θ η ζ β` is `StaticChecks` for the arc family with the strip tolerance `β` free. `rows_of_sup`: bounds of the slope on the cells and of
the single jumps suffice, no squares and no integral. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Split
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Moving Moving.Trial Moving.Zone
open Inward.Jumps Inward.Jumps.Claims
open InnerPaper.Near InnerPaper.Near.TrialGrid
set_option maxHeartbeats 17000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
variable {θ η ζ β e : ℝ} {x : Fin 13 → ℝ}

/-- The rows of the arc family at one phase with tolerances `η` (gradient), `ζ` (jumps), `β` (slope on the cells enlarged by 0.45). -/
structure Rows (θ η ζ β : ℝ) : Prop where
  gradient : TrialCost.score classical 44 (basic (short θ) Outer.Arc.cells (Outer.Arc.argument θ)) ≤ η
  jumps : (∑ i, Central.dens classical (shortCuts θ i)*(staticJump classical 44 (short θ) Outer.Arc.cells (Outer.Arc.argument θ) (shortSel i))^2) ≤ ζ^2
  strip : ∀ i, mobile shortSel i → ∀ x ∈ Icc (short θ i.castSucc-0.45) (short θ i.succ+0.45),
    |staticSlope classical 44 (short θ) Outer.Arc.cells (Outer.Arc.argument θ) i x| ≤ β

theorem Rows.of_static (h : StaticChecks classical 44 (short θ) Outer.Arc.cells (Outer.Arc.argument θ) shortSel (shortCuts θ) η ζ)
    {η' ζ' β' : ℝ} (hη : η ≤ η') (hz : 0 ≤ ζ) (hζ : ζ ≤ ζ') (hβ : 5e-11 ≤ β') : Rows θ η' ζ' β' :=
  ⟨h.gradient.trans hη,h.jumps.trans (pow_le_pow_left₀ hz hζ 2),fun i hi x hx => (h.strip i hi x hx).trans hβ⟩

theorem Rows.static (h : Rows θ η ζ 5e-11) :
    StaticChecks classical 44 (short θ) Outer.Arc.cells (Outer.Arc.argument θ) shortSel (shortCuts θ) η ζ :=
  ⟨h.gradient,h.jumps,h.strip⟩

theorem Rows.mono (h : Rows θ η ζ β) {η' ζ' β' : ℝ} (hη : η ≤ η') (hz : 0 ≤ ζ) (hζ : ζ ≤ ζ') (hβ : β ≤ β') : Rows θ η' ζ' β' :=
  ⟨h.gradient.trans hη,h.jumps.trans (pow_le_pow_left₀ hz hζ 2),fun i hi x hx => (h.strip i hi x hx).trans hβ⟩

/-- `StaticChecks.initial` with a free strip tolerance. -/
theorem Rows.initial {v : Fin 8 → ℝ} {q : Fin 12 → ℝ} (h : Rows θ η ζ β) (hv : ∀ j, |v j| ≤ 0.45)
    (r : Grid (state (short θ) Outer.Arc.cells (Outer.Arc.argument θ) shortSel v q) shortSel (shortCuts θ) v) :
    let D := state (short θ) Outer.Arc.cells (Outer.Arc.argument θ) shortSel v q
    V13.Flow.fitted D (Central.dens classical) 0.04 0 = arcCost θ ∧
    V13.Flow.fieldNorm D (Central.dens classical) 0 (V13.Flow.Gfield D (Central.dens classical) 0.04 0) ≤ η ∧
    (∑ i, Central.dens classical (shortCuts θ i)*(contrast classical D shortSel i)^2) ≤ ζ^2 ∧
    ∀ z ∈ Icc (0:ℝ) 1, ∀ i, ∀ x ∈ Icc (V13.Flow.left (D i) z)
      (V13.Flow.right (D i) z) \ Icc (V13.Flow.left (D i) 0) (V13.Flow.right (D i) 0),
      |V13.Flow.Gfield D (Central.dens classical) 0.04 0 i x| ≤ β := by
  have hL : (0:ℝ) < 44 := by norm_num
  have hl := (short_ends θ).1
  have hr := (short_ends θ).2
  have b := partition (L:=44) r hl hr
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have he := zero_signal (short θ) Outer.Arc.cells (Outer.Arc.argument θ) shortSel v q
  have hb := posterior hL r b h₀ classical
  rw [he] at hb
  refine ⟨?_,?_,?_,?_⟩
  · rw [agrees hL r b h₀ classical,he]; rfl
  · rw [zero_score hL r b classical,he]
    exact h.gradient
  · have hc (i) : contrast classical (state (short θ) Outer.Arc.cells (Outer.Arc.argument θ) shortSel v q) shortSel i =
        staticJump classical 44 (short θ) Outer.Arc.cells (Outer.Arc.argument θ) (shortSel i) := by
      simp only [contrast,V13.Flow.jump,V13.Flow.left,V13.Flow.cut,V13.Flow.val,←hb,zero_mul,add_zero]
      rfl
    simp only [hc]
    exact h.jumps
  intro z hz i x hx
  simp only [V13.Flow.left,V13.Flow.right,V13.Flow.cut,zero_mul,add_zero] at hx
  have ha := mobile_at (a:=short θ) (sel:=shortSel) (i:=i) hz hv hx
  simp only [V13.Flow.Gfield,V13.Flow.val,←hb,zero_mul,add_zero]
  exact h.strip i ha.1 x ha.2

/-- What a node evaluator without squares has to give: the slope on every cell (enlarged by 0.45 on the ten moving cells) and the eight
free jumps. -/
structure SupRows (θ e z β : ℝ) : Prop where
  inside : ∀ i, ∀ x ∈ Icc (short θ i.castSucc) (short θ i.succ),
    |staticSlope classical 44 (short θ) Outer.Arc.cells (Outer.Arc.argument θ) i x| ≤ e
  jump : ∀ i : Fin 8, |staticJump classical 44 (short θ) Outer.Arc.cells (Outer.Arc.argument θ) (shortSel i)| ≤ z
  strip : ∀ i, mobile shortSel i → ∀ x ∈ Icc (short θ i.castSucc-0.45) (short θ i.succ+0.45),
    |staticSlope classical 44 (short θ) Outer.Arc.cells (Outer.Arc.argument θ) i x| ≤ β

theorem score_of_sup {p : Parameters} {L : ℝ} {U : ℝ → ℝ} (he : 0 ≤ e)
    (hG : ∀ᵐ x ∂p.source.restrict (Icc (-L) L), |gradient (p.source.restrict (Icc (-L) L)) id U 0 0.04 x| ≤ e) :
    TrialCost.score p L U ≤ e := by
  let μ := p.source.restrict (Icc (-L) L)
  have hf : IsFiniteMeasure μ := by unfold μ; infer_instance
  refine Real.sqrt_le_iff.mpr ⟨he,?_⟩
  have hm : (μ univ).toReal ≤ 1 := by
    have h : μ univ ≤ 1 := (Measure.restrict_apply_univ (μ:=p.source) (Icc (-L) L)).trans_le prob_le_one
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
  have h := norm_integral_le_of_norm_le_const (μ:=μ) (C:=e^2)
    (f:=fun x => (gradient μ id U 0 0.04 x)^2) (hG.mono fun x hx => by
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
  refine (le_abs_self _).trans (h.trans ?_)
  exact (mul_le_of_le_one_right (sq_nonneg _) hm)

theorem dens_sum (θ : ℝ) : (∑ i : Fin 8, Central.dens classical (shortCuts θ i)) ≤ 1 := by
  have h (y : ℝ) : Central.dens classical y ≤ 0.08 := by
    rw [dens_eq rfl]
    refine (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (show -(y^2)/50 ≤ 0 by nlinarith)) (by positivity)).trans ?_
    linarith only [Outer.Gap.Lift.normal_high]
  refine (Finset.sum_le_sum fun i _ => h _).trans ?_
  norm_num

theorem cell_of {m : ℕ} (a : Fin (m+2) → ℝ) {y : ℝ} (h₀ : a 0 < y) (h₁ : y ≤ a (Fin.last (m+1))) :
    ∃ i : Fin (m+1), y ∈ Ioc (a i.castSucc) (a i.succ) := by
  by_contra! hn
  have h (i : Fin (m+2)) : a i < y := by
    induction i using Fin.induction with
    | zero => exact h₀
    | succ i hi => exact lt_of_not_ge fun hh => hn i ⟨hi,hh⟩
  exact absurd (h (Fin.last (m+1))) (not_lt_of_ge h₁)

theorem Rows.of_sup (h : SupRows θ e ζ β) (hθ : θ ∈ Icc (0:ℝ) 3.355) (he : 0 ≤ e) : Rows θ e ζ β := by
  refine ⟨score_of_sup he ?_,?_,h.strip⟩
  · have r := short_grid hθ.1 hθ.2 0 (v:=fun _ => 0) (fun _ => by norm_num)
    have b := partition (L:=44) r (short_ends θ).1 (short_ends θ).2
    have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
    have hed : edges (shortTrial 0 θ (fun _ => 0)) 0 = short θ := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · change short θ 0 + 0 * _ = short θ 0
        rw [zero_mul,add_zero]
      change short θ j.succ + 0 * _ = short θ j.succ
      rw [zero_mul,add_zero]
    have hne : ∀ᵐ y ∂classical.source.restrict (Icc (-44) 44), y ≠ (-44:ℝ) := by
      have hh : ∀ᵐ y ∂classical.source, y ≠ (-44:ℝ) := by simp [ae_iff]
      exact hh.filter_mono ae_restrict_le
    filter_upwards [hne,ae_restrict_mem measurableSet_Icc] with y hy hm
    obtain ⟨i,hi⟩ := cell_of (short θ) (y:=y) (by rw [(short_ends θ).1]; exact lt_of_le_of_ne hm.1 hy.symm)
      (hm.2.trans_eq (short_ends θ).2.symm)
    have hc := one_cell r b h₀ (x:=y) (i:=i) (by rw [hed]; exact hi) (u (short θ) Outer.Arc.cells (Outer.Arc.argument θ))
    rw [hed] at hc
    have hs := h.inside i y ⟨hi.1.le,hi.2⟩
    unfold staticSlope at hs
    rw [←hc] at hs
    exact hs
  · refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (show _ ≤ ζ^2 by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h.jump i) 2) (gaussianPDFReal_nonneg ..)).trans ?_
    rw [←Finset.sum_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (dens_sum θ)
end Wits.Gaussian.V14.Split
end

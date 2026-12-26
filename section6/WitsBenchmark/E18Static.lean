/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E18Samples

@[expose] public section

/-! Claim E.18. The static tables of the arc and of the wide family from finitely many
values of the evaluator families. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
open Bernstein Bernstein.Tables Outer.Debit.Moving Outer.Debit.Moving.Trial
open V13.FixedPath hiding blend
open InnerPaper.Near.TrialGrid.Static
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem arc_chart {c h : ℝ} (hh : 0 ≤ h) (h₁ : |arcX c|+2*h/pin*1.40834 < 1.06)
    (h₂ : 2*h/pin*0.99167 < 0.0445) (h₃ : |arcX c|+2*h/pin < 1.05) :
    Chart arcX (box 1.06 0.0445) {x | |x| < 1.05} 2.4 c h (arcPoint c h) where
  radius := by norm_num
  smooth := by unfold arcPoint; fun_prop
  inside := fun z hz => jouk_box hz (div_nonneg (by linarith only [hh]) pin_pos.le)
    (by norm_num) (by norm_num) h₁ h₂
  real := arc_point_real c h
  range := fun τ hτ => by
    have hb : 0 ≤ 2*h/pin := div_nonneg (by linarith only [hh]) pin_pos.le
    have he : arcX (c+h*τ) = arcX c+2*h/pin*τ := by unfold arcX; ring
    change |arcX (c+h*τ)| < 1.05
    rw [he]
    refine (abs_add_le _ _).trans_lt (lt_of_le_of_lt (add_le_add le_rfl ?_) h₃)
    rw [abs_mul,abs_of_nonneg hb]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr hτ) hb).trans_eq (mul_one _)

theorem original_chart {i : ℕ} (hi : i < 28) :
    Chart arcX (box 1.06 0.0445) {x | |x| < 1.05} 2.4 (center12 i) span12
      (arcPoint (center12 i) span12) := by
  have hv : (i:ℝ) ≤ 27 := by exact_mod_cast Nat.le_of_lt_succ hi
  have hp := pin_pos.ne'
  have h₁ : arcX (center12 i) = (i+1/2)/14-1 := by
    rw [arcX,center12]
    field_simp
    ring
  have h₂ : 2*span12/pin = 0.625/14 := by
    rw [span12]
    field_simp
    ring
  have h₃ : |((i:ℝ)+1/2)/14-1| ≤ 27/28 := by
    rw [abs_le]
    constructor <;> linarith only [hv,Nat.cast_nonneg (α := ℝ) i]
  refine arc_chart (by norm_num [span12,pin]) ?_ (by rw [h₂]; norm_num) ?_
  all_goals
    rw [h₁,h₂]
    norm_num at h₃ ⊢
    linarith only [h₃]

theorem extended_chart : Chart arcX (box 1.06 0.0445) {x | |x| < 1.05} 2.4 (pin+0.035) 0.04375
    (arcPoint (pin+0.035) 0.04375) := by
  refine arc_chart (by norm_num) ?_ (by norm_num [pin]) ?_
  all_goals
    rw [arcX,abs_of_pos (by norm_num [pin])]
    norm_num [pin]

theorem wide_chart {c : ℝ} (hc : |c-pin| ≤ 0.06) :
    Chart wideX (box 1.134 0.43) {x | |x| < 1.13} 1.9 c 0.10 (widePoint c) where
  radius := by norm_num
  smooth := by unfold widePoint; fun_prop
  inside := fun z hz => by
    have hx : |wideX c| ≤ 0.375 := by
      rw [wideX,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
      exact hc.trans (by norm_num)
    exact jouk_box (P := 1.21316) (Q := 0.68685) hz (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [hx]) (by norm_num)
  real := wide_point_real c
  range := fun τ hτ => by
    refine wide_range ?_
    have h₁ := abs_le.mp hc
    rw [abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,hτ.1,hτ.2]

def arcTrack (i : Fin 12) : Prop := i ≠ 0 ∧ i ≠ 11

theorem arc_match {w : Force.Family 11} (h₁ : w.nodes = short) (h₂ : w.coeff = Outer.Arc.cells)
    (h₃ : w.arg = Outer.Arc.argument) : Match w arcTrial arcX := by
  refine ⟨fun θ j => ?_,h₂,h₃,arcX_rate⟩
  rw [h₁]
  rfl
theorem wide_match {w : Force.Family 12} (h₁ : w.nodes = Outer.Debit.Moving.Trial.wide)
    (h₂ : w.coeff = Outer.Wide13.cells) (h₃ : w.arg = Outer.Wide13.argument) :
    Match w wideTrial wideX := by
  refine ⟨fun θ j => ?_,h₂,h₃,wideX_rate⟩
  rw [h₁]
  rfl

/-- One arc panel of the static tables. -/
theorem arc_samples (E : Expands) {w : Force.Family 11} (h₀ : w.level = 44) (h₁ : w.nodes = short)
    (h₂ : w.coeff = Outer.Arc.cells) (h₃ : w.arg = Outer.Arc.argument) {c h A B : ℝ}
    (ch : Chart arcX (box 1.06 0.0445) {x | |x| < 1.05} 2.4 c h (arcPoint c h))
    (hN : StaticNodes (fun θ => arcFamily (arcX θ)) 110 55 c h 1.14 A B 2.1e-12 5 arcTrack) :
    Samples 110 55 2.4 c h 1.14 A B 2.1e-12 44 short Outer.Arc.cells Outer.Arc.argument 5
      (fun i => i ≠ 0 ∧ i ≠ 11) := by
  have hq := arc_match h₁ h₂ h₃
  have hf (θ : ℝ) := arc_family (arcX θ)
  have a₁ := gradient_test E hq arc_inner ch (n := 110) (v := A) fun j hj => by
    rw [hf]; exact hN.eta j hj
  have a₂ := jump_test E hq arc_inner ch (n := 110) (v := B) 5 fun j hj => by
    rw [hf]; exact hN.zeta j hj
  rw [h₀,h₁,h₂,h₃] at a₁ a₂
  refine ⟨a₁,a₂,fun i hi => ?_⟩
  have a₃ := strip_test E hq arc_inner ch (l := 55) (q := 1.14) (v := 2.1e-12) arc_check arc_scale
    (arc_strips i hi) (by norm_num) (by norm_num) (by rw [abs_of_pos] <;> norm_num) fun j hj k hk => by
      rw [hf]; exact hN.rows i hi j hj k hk
  unfold Force.Family.slope at a₃
  rw [h₀,h₁,h₂,h₃] at a₃
  exact a₃

/-- One wide panel of the static tables. -/
theorem wide_samples (E : Expands) {w : Force.Family 12} (h₀ : w.level = 49.4)
    (h₁ : w.nodes = Outer.Debit.Moving.Trial.wide)
    (h₂ : w.coeff = Outer.Wide13.cells) (h₃ : w.arg = Outer.Wide13.argument) {c : ℝ}
    (hc : |c-pin| ≤ 0.06)
    (hN : StaticNodes (fun θ => wideFamily (wideX θ)) 240 120 c 0.10 1.15 4e-30 2e-31 1.2e-12 6
      (fun _ => True)) : wideSamples c := by
  have hq := wide_match h₁ h₂ h₃
  have hf (θ : ℝ) := wide_family (wideX θ)
  have a₁ := gradient_test E hq wide_inner (wide_chart hc) (n := 240) (v := 4e-30) fun j hj => by
    rw [hf]; exact hN.eta j hj
  have a₂ := jump_test E hq wide_inner (wide_chart hc) (n := 240) (v := 2e-31) 6 fun j hj => by
    rw [hf]; exact hN.zeta j hj
  rw [h₀,h₁,h₂,h₃] at a₁ a₂
  refine ⟨a₁,a₂,fun i _ => ?_⟩
  have a₃ := strip_test E hq wide_inner (wide_chart hc) (l := 120) (q := 1.15) (v := 1.2e-12)
    wide_check wide_scale (wide_strips i) (by norm_num) (by norm_num)
    (by rw [abs_of_pos] <;> norm_num) fun j hj k hk => by
      rw [hf]; exact hN.rows i trivial j hj k hk
  unfold Force.Family.slope at a₃
  rw [h₀,h₁,h₂,h₃] at a₃
  exact a₃

/-- The whole static table, from finitely many values of the two evaluator families. -/
theorem static_tables (E : Expands)
    {w : Force.Family 11} (h₀ : w.level = 44) (h₁ : w.nodes = short)
    (h₂ : w.coeff = Outer.Arc.cells) (h₃ : w.arg = Outer.Arc.argument)
    {v : Force.Family 12} (k₀ : v.level = 49.4) (k₁ : v.nodes = Outer.Debit.Moving.Trial.wide)
    (k₂ : v.coeff = Outer.Wide13.cells) (k₃ : v.arg = Outer.Wide13.argument)
    (hO : ∀ i : ℕ, i < 28 → StaticNodes (fun θ => arcFamily (arcX θ)) 110 55 (center12 i) span12
      1.14 1e-26 1e-23 2.1e-12 5 arcTrack)
    (hE : StaticNodes (fun θ => arcFamily (arcX θ)) 110 55 (pin+0.035) 0.04375
      1.14 1e-24 5e-26 2.1e-12 5 arcTrack)
    (hW : ∀ c ∈ ({pin-0.06,pin+0.06} : Set ℝ), StaticNodes (fun θ => wideFamily (wideX θ))
      240 120 c 0.10 1.15 4e-30 2e-31 1.2e-12 6 (fun _ => True)) : Tables where
  first := fun i hi => arc_samples E h₀ h₁ h₂ h₃ (original_chart hi) (hO i hi)
  next := arc_samples E h₀ h₁ h₂ h₃ extended_chart hE
  wide := fun c hc => wide_samples E k₀ k₁ k₂ k₃ (by
    rcases hc with rfl|rfl <;> norm_num [abs_of_pos,abs_of_neg]) (hW c hc)

end Wits.Gaussian.V14.Interpolation.Extension

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP52Mesh_T

@[expose] public section

section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V13.FixedPath Phase.Ellipse.Motion
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000
set_option Elab.async false
variable {m : ℕ} {x l r : ℝ}

theorem crossing {B : Fin (m+1) → ℝ} (hl : B 0 < x) (hr : x ≤ B (Fin.last m)) :
    ∃ i : Fin m, x ∈ Icc (B i.castSucc) (B i.succ) := by
  by_contra hn
  have h (i : Fin (m+1)) : B i < x := by
    induction i using Fin.induction with
    | zero => exact hl
    | succ i ih =>
      apply lt_of_not_ge
      intro hi
      exact hn ⟨i,ih.le,hi⟩
  exact not_le_of_gt (h _) hr

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
end
end
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {r m h a b : ℕ} {f : ℕ → ℕ} {c e : List ℤ}

variable {i j : ℤ} {χ v : List ℤ} {R U q : ℕ}

open V13.FixedPath
variable {ξ : ℂ} {d₀ d₁ x₀ x₁ : ℝ}

open MeasureTheory
variable {χ₀ D₀ : ℝ} {receiver : ℝ → ℝ}

open Phase.Ellipse.Motion

theorem real_slope (k : ℕ) (p : Outer.Polynomial) (x z : ℝ) :
    slope x k p z = (total (productValue (valuesAt x) (tangent z 1)) k p:ℂ) := by
  induction p generalizing k with
  | nil => simp [slope,total]
  | cons l p ih =>
    rw [slope,total,productValue,real_derivative,phase_on_real,ih,cut_value,cutPos]
    push_cast
    rfl

theorem spatial_bound (hs : strip p x) (hz : |z| ≤ 1.25) :
    |spatial p x z| < 0.25 := by
  have hh := hs z hz
  rw [(path_deriv _ _ _ _).deriv,real_slope,Complex.norm_real,Real.norm_eq_abs] at hh
  exact hh

theorem spatial_lip (hs : strip p x) (hz : |z| ≤ 1.25) (hw : |w| ≤ 1.25) :
    |Outer.trial p x z-Outer.trial p x w| ≤ 0.25*|z-w| := by
  have hd (t : ℝ) : HasDerivAt (Outer.trial p x) (spatial p x t) t := trial_derivative 0 p x t
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => (hd t).differentiableAt)
    (C:=0.25) (fun t ht => by
      rw [(hd t).deriv,Real.norm_eq_abs]
      exact (spatial_bound hs (abs_le.mpr ht)).le)
    (convex_Icc (-1.25:ℝ) 1.25) (abs_le.mp hw) (abs_le.mp hz)
  simpa only [Real.norm_eq_abs] using hh

theorem spot (hz : |z| ≤ 1.15) : ∃ j, |z-ruleNode j| < 0.152 := by
  obtain ⟨h₀,h₁⟩ := abs_le.mp hz
  obtain ⟨h₂,h₃⟩ := extreme_nodes
  by_cases h : ruleNode 0 < z
  · by_cases h' : z ≤ ruleNode 47
    · obtain ⟨j,ha,hb⟩ := Outer.Debit.Moving.Matrix.Translate.crossing
        (B:=fun i : Fin (47+1) => ruleNode i) h h'
      exact ⟨j.castSucc,by rw [abs_of_nonneg (sub_nonneg.mpr ha)]
                           linarith only [hb,(rule_steps j).2]⟩
    exact ⟨47,abs_lt.mpr ⟨by linarith only [h'],by linarith only [h₁,h₃]⟩⟩
  exact ⟨0,abs_lt.mpr ⟨by linarith only [h₂,h₀],by linarith only [h]⟩⟩

theorem nearby (hg : EncoderFacts n x d χ₀ c e p) (hz : |z| ≤ 1.15) :
    ∃ j, |Outer.trial p x z-Outer.trial p x (ruleNode j)| < 0.038 := by
  obtain ⟨j,hj⟩ := spot hz
  exact ⟨j,(spatial_lip hg.spatial (hz.trans (by norm_num))
    ((nodes j).2.le.trans (by norm_num))).trans_lt (by linarith only [hj])⟩

theorem raw_local : controls 4495 455 (fun _ => 10) offsetLocal
    Outer.Local13.cuts Outer.Local13.cells = true := by decide +kernel

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables
end
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference Bernstein.Tables
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {θ x u w z y : ℝ}

theorem local_center_bound (hx : |x| ≤ 1.05) (i : Cell) (hz : |z| ≤ 1) :
    |Outer.trial (Local13.cells i) x z-0.004*x| ≤ 44.95 := by
  have hh := all_control hx local13 (real_local hx) (by decide +kernel) raw_local i
  rw [offsetLocal,Bernstein.Tables.offset_value] at hh
  have he : Outer.ordinate 0+x*Outer.ordinate 3200000000000000000 = 0.004*x := by
    norm_num [Outer.ordinate,Outer.scale];ring
  rw [he] at hh
  exact (hh.signal z hz).le.trans (by norm_num)

theorem extended_node_near (ht : |θ-phase| ≤ 0.004) (i : Cell) (hz : |z| ≤ 1.15) :
    |cellSeries θ i z| ≤ 45 ∧ ∃ j, |cellSeries θ i z-nodeSignal θ i j| ≤ 0.038 := by
  have hx : |argument θ| ≤ 1 := wide_phase_bound ht
  have hx' : |argument θ| ≤ 1.05 := hx.trans (by norm_num)
  obtain ⟨j,hj⟩ := nearby (fixed_local hx' i).facts hz
  have hd : |cellSeries θ i z-nodeSignal θ i j| ≤ 0.038 := by
    rw [nodeSignal,nodePoint,wide_from_cell ht,←Inward.Reach.Joint.trial_eq,←Inward.Reach.Joint.trial_eq]
    exact hj.le
  refine ⟨?_,j,hd⟩
  have hc := local_center_bound hx' i (nodes_checked j).2.le
  rw [Inward.Reach.Joint.trial_eq] at hc
  have hw : |0.004*argument θ| ≤ 0.004 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.004)]
    exact mul_le_of_le_one_right (by norm_num) hx
  have hb := (abs_sub_abs_le_abs_sub _ _).trans hc
  rw [nodeSignal,nodePoint,wide_from_cell ht] at hd
  linarith only [(abs_sub_abs_le_abs_sub _ _).trans hd,hb,hw]

theorem weight_floor (ht : |θ-phase| ≤ 0.004) (i : Cell) (j : Fin 48) :
    9e-26 ≤ nodeWeight θ i j := by
  have hx : |nodePoint θ i j| ≤ 50 :=
    (wide_cell_radius ht (wide_phase_point ht i (nodes_checked j).2.le)).le
  have hu : (0.39:ℝ) ≤ unitFactor := (by norm_num : (0.39:ℝ) ≤ 0.3989422804014326).trans normal_hull.1.le
  have he : Real.exp 50 ≤ (2.72:ℝ)^50 := by
    rw [show (50:ℝ)=(50:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  have hh : 1/(2.72:ℝ)^50 ≤ V13.FixedPath.sourceShape (nodePoint θ i j) := by
    rw [V13.FixedPath.sourceShape,Real.exp_neg,←one_div]
    refine one_div_le_one_div_of_le (Real.exp_pos _) ((Real.exp_le_exp.mpr ?_).trans he)
    nlinarith only [(abs_le.mp hx).1,(abs_le.mp hx).2]
  have h := mul_le_mul (wide_grid_weight ht i j).le (mul_le_mul
    (div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 5)) hh (by positivity) (by positivity))
      (by positivity) (le_trans (by norm_num) (wide_grid_weight ht i j).le)
  exact (le_trans (by norm_num) h)

theorem ratio_60 (hu : |u| ≤ 45) (hw : |w| ≤ 45) (huw : |u-w| ≤ 0.038) (hy : |y| ≤ 60) :
    V13.Flow.gauss (y-u) ≤ 60*V13.Flow.gauss (y-w) := by
  have h : |2*y-u-w| ≤ 210 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,(abs_le.mp hw).1,
      (abs_le.mp hw).2,(abs_le.mp hy).1,(abs_le.mp hy).2]
  have hh : |(u-w)*(2*y-u-w)| ≤ 0.038*210 := by
    rw [abs_mul];exact mul_le_mul huw h (abs_nonneg _) (by norm_num)
  have he : Real.exp 4 ≤ 60 := by
    rw [show (4:ℝ)=(4:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 4).trans (by norm_num)
  have ha : -((y-u)^2/2) ≤ 4 + -((y-w)^2/2) := by linarith only [(abs_le.mp hh).2]
  rw [V13.Flow.gauss,V13.Flow.gauss,mul_left_comm (60:ℝ)]
  refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr ha).trans ?_) norm_pos.le
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le

theorem near_gap (ht : |θ-phase| ≤ 0.004) (i : Cell) (j : Fin 48)
    (hu : |u| ≤ 45) (huw : |u-nodeSignal θ i j| ≤ 0.038) (hy : |y| ≤ 60) :
    nodeWeight θ i j * |factorGap true θ u y| ≤ 60*(10^4*(6/10^47)) := by
  have h := ratio_60 hu (wide_grid_amplitude ht i j).le huw hy
  have hn := (wide_small_weight ht i j).1.le
  have hd : nodeWeight θ i j*V13.Flow.gauss (y-u) ≤ 60*gridDensity θ y := by
    refine (mul_le_mul_of_nonneg_left h hn).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (wide_retain_one ht y i j) (by norm_num)
  have hh := mul_le_mul_of_nonneg_left (wide_part_gap ht hu hy true) hn
  rw [←mul_assoc] at hh
  refine hh.trans ?_
  simp only [if_true]
  refine (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 10^4*|gridFit θ y-fitted0 θ y|)).trans ?_
  rw [mul_assoc,mul_left_comm (gridDensity θ y)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (wide_refit_bound ht y).le
    (by norm_num)) (by norm_num)

def stripMesh (θ : ℝ) (i : Cell) (z : ℝ) :=
  shortRow true (gridFit θ) (pointW (phaseCut θ) i z) (cellSeries θ i z)

theorem strip_error (ht : |θ-phase| ≤ 0.004) (i : Cell) (hz : |z| ≤ 1.15) :
    |rowG (fitted0 θ) θ i z - stripMesh θ i z| ≤ 5e-14 := by
  obtain ⟨hu,j,hj⟩ := extended_node_near ht i hz
  obtain ⟨hm,h₁⟩ := wide_small_weight ht i j
  have he := wide_combined_error ht hu hm h₁ true (pointW (phaseCut θ) i z)
    (fun _ => near_gap ht i j hu hj)
  refine le_of_mul_le_mul_left (he.trans ?_) hm
  exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right (weight_floor ht i j)
    (by norm_num : (0:ℝ) ≤ 5e-14))

theorem sample_strip_error (ht : |θ-phase| ≤ 0.004) (i : Cell) (z : ℝ) :
    |onCell classical i θ z - stripMesh θ i (1.15*Real.cos z)| ≤ 5e-14 := by
  have hi : inCell i 1.15 θ z = pointW (phaseCut θ) i (1.15*Real.cos z) := by
    rw [inCell,Inward.Reach.Joint.cuts_eq,pointW,spanW]
    ring
  rw [onCell,hi,physical_source_row classical ht,actual_fitted ht]
  apply strip_error ht
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1.15)]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)

structure MeshSamples : Prop where
  energy : ∀ j : ℕ, j ≤ 70 → meshEnergy (phasePoint (node 70 j)) ≤ 3e-30-1e-33
  jumps : ∀ j : ℕ, j ≤ 70 → meshJump (phasePoint (node 70 j)) ≤ 1.5e-31-2.5e-34
  strips : ∀ i : Cell, ∀ k : ℕ, k ≤ 24 → ∀ j : ℕ, j ≤ 70 →
    |stripMesh (phasePoint (node 70 j)) i (1.15*Real.cos (node 24 k))| ≤ 1.15e-12

theorem MeshSamples.rows (h : MeshSamples) : MeshRows := by
  refine ⟨h.energy,h.jumps,?_⟩
  intro i k hk j hj
  have ht : |phasePoint (node 70 j)-phase| ≤ 0.004 := by
    rw [phasePoint,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.004)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  linarith only [(abs_sub_abs_le_abs_sub _ _).trans (sample_strip_error ht i (node 24 k)),
    h.strips i k hk j hj]

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.JoinSharpRoute_S
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

/-! The benchmark signal: both one-sided limits at every switch, the jump heights and |iota'| < .04. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Printed
open Wits.Gaussian.V14.Inward
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace Arc.Ledger
open Reach Remote MatrixProof Central
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
set_option Elab.async false
variable {x y z : ℝ}

theorem cheb_diff (as : List ℝ) (n : ℕ) (hz : z ∈ Ioo (-1:ℝ) 1) :
    DifferentiableAt ℝ (Reference.cheb n as) z := by
  induction as generalizing n with
  | nil => exact differentiableAt_const _
  | cons a as ih =>
    have hc : DifferentiableAt ℝ Real.arccos z :=
      (Real.hasDerivAt_arccos hz.1.ne' hz.2.ne).differentiableAt
    exact ((Real.differentiable_cos.differentiableAt.comp z (hc.const_mul (n:ℝ))).const_mul a).add
      (ih (n+1))

theorem branch_diff (p : Piece) (hx : x ∈ Ioo p.1 p.2.1) :
    DifferentiableAt ℝ (Reference.branch p) x := by
  have hp : 0 < p.2.1-p.1 := sub_pos.mpr (hx.1.trans hx.2)
  have hz : (2*x-p.1-p.2.1)/(p.2.1-p.1) ∈ Ioo (-1:ℝ) 1 := by
    rw [mem_Ioo,lt_div_iff₀ hp,div_lt_iff₀ hp]
    constructor <;> linarith only [hx.1,hx.2]
  have hi : DifferentiableAt ℝ (fun x : ℝ => (2*x-p.1-p.2.1)/(p.2.1-p.1)) x := by fun_prop
  exact (cheb_diff p.2.2 0 hz).comp x hi

/-- The sum of the absolute degree-weighted coefficients, scaled to `x`, is below `.036` on every cell. -/
def steep (c : Piece) : Prop := 2*ClassicalBounds.charge 0 c.2.2 ≤ 0.036*(c.2.1-c.1)
theorem steep0 : steep pc0 := by norm_num [steep,pc0,ClassicalBounds.charge,abs_div]
theorem steep1 : steep pc1 := by norm_num [steep,pc1,ClassicalBounds.charge,abs_div]
theorem steep2 : steep pc2 := by norm_num [steep,pc2,ClassicalBounds.charge,abs_div]
theorem steep3 : steep pc3 := by norm_num [steep,pc3,ClassicalBounds.charge,abs_div]
theorem steep4 : steep pc4 := by norm_num [steep,pc4,ClassicalBounds.charge,abs_div]
theorem steep5 : steep pc5 := by norm_num [steep,pc5,ClassicalBounds.charge,abs_div]
theorem steep6 : steep pc6 := by norm_num [steep,pc6,ClassicalBounds.charge,abs_div]
theorem all_steep (j : Fin 7) : steep (sourcePiece j) := by
  fin_cases j
  · exact steep0
  · exact steep1
  · exact steep2
  · exact steep3
  · exact steep4
  · exact steep5
  exact steep6

theorem branch_lip {c : Piece} (hc : steep c)
    (hx : x ∈ Ioo c.1 c.2.1) (hy : y ∈ Ioo c.1 c.2.1) :
    |Reference.branch c x - Reference.branch c y| ≤ 0.036 * |x-y| := by
  have hp : 0 < c.2.1-c.1 := sub_pos.mpr (hx.1.trans hx.2)
  have hh (w : ℝ) (hw : w ∈ Ioo c.1 c.2.1) :
      (2*w-c.1-c.2.1)/(c.2.1-c.1) ∈ Icc (-1:ℝ) 1 := by
    rw [mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith only [hw.1,hw.2]
  apply (cheb_change c.2.2 0 (hh x hx) (hh y hy)).trans
  rw [←sub_div,show 2*x-c.1-c.2.1-(2*y-c.1-c.2.1)=2*(x-y) by ring,
    abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2),←mul_div_assoc,div_le_iff₀ hp]
  have h : 2*ClassicalBounds.charge 0 c.2.2 ≤ 0.036*(c.2.1-c.1) := hc
  linarith only [mul_le_mul_of_nonneg_right h (abs_nonneg (x-y))]

theorem branch_slope (j : Fin 7) (hx : x ∈ Ioo (sourcePiece j).1 (sourcePiece j).2.1) :
    |deriv (Reference.branch (sourcePiece j)) x| ≤ 0.036 := by
  have hd := (branch_diff _ hx).hasDerivAt
  have h := hd.le_of_lip' (C:=0.036) (by norm_num) (by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    simpa only [Real.norm_eq_abs] using branch_lip (all_steep j) hy hx)
  simpa only [Real.norm_eq_abs] using h

theorem reference_cell (j : Fin 7) (hx : x ∈ Ioo (sourcePiece j).1 (sourcePiece j).2.1) :
    I94 x = Reference.branch (sourcePiece j) x := by
  have hp : 0 < x := (source_nonneg j).trans_lt hx.1
  rw [I94,Reference.odd,if_neg hp.ne',if_pos hp,chosen j hx]

theorem reference_odd (x : ℝ) : I94 (-x) = -I94 x := by
  have h : -I94 (- -x) = I94 (-x) := congrFun (Orient.mirrors _ _) (-x)
  rw [neg_neg] at h
  exact h.symm

theorem reference_outward (s : Bool) : outward I94 s = I94 := by
  funext x
  cases s
  · simp only [outward,mirror,Bool.false_eq_true,if_false,reference_odd,neg_neg]
  rfl

/-- The seven positive cells of the benchmark cover `(0, 49.4]` up to the six switches. -/
theorem in_cell (hx : x ∈ Ioc (0:ℝ) 49.4) (hn : ∀ i, x ≠ cut i) :
    ∃ j, x ∈ Ioo (sourcePiece j).1 (sourcePiece j).2.1 := by
  have h0 : (sourcePiece 0).1 = 0 := by
    change pc0.1 = 0
    norm_num [pc0]
  have h6 : 49.4 < (sourcePiece 6).2.1 := by
    change 49.4 < pc6.2.1
    norm_num [pc6]
  by_contra! hbad
  have hs (n : ℕ) (h : n < 7) : (sourcePiece ⟨n,h⟩).1 < x := by
    induction n with
    | zero => exact h0.trans_lt hx.1
    | succ n ih =>
      let i : Fin 6 := ⟨n,by omega⟩
      have hl : (sourcePiece i.castSucc).1 < x := ih (by omega)
      obtain ⟨h₁,h₂,_,_⟩ := junction i
      change (sourcePiece i.succ).1 < x
      rw [h₁]
      apply lt_of_le_of_ne _ (hn i).symm
      rw [←h₂]
      exact le_of_not_gt fun hh => hbad i.castSucc ⟨hl,hh⟩
  exact hbad 6 ⟨hs 6 (by decide),hx.2.trans_lt h6⟩

/-- `|iota'| < .04` at every point of `D` except the twelve switches and the origin. -/
theorem reference_slope (hx : |x| ≤ 49.4) (h₀ : x ≠ 0) (hn : ∀ s i, x ≠ mirror s (cut i)) :
    DifferentiableAt ℝ I94 x ∧ |deriv I94 x| < 0.04 := by
  have pos (y : ℝ) (hy : y ∈ Ioc (0:ℝ) 49.4) (hm : ∀ i, y ≠ cut i) :
      ∃ m, HasDerivAt I94 m y ∧ |m| < 0.04 := by
    obtain ⟨j,hj⟩ := in_cell hy hm
    have he : I94 =ᶠ[𝓝 y] Reference.branch (sourcePiece j) := by
      filter_upwards [isOpen_Ioo.mem_nhds hj] with w hw using reference_cell j hw
    exact ⟨_,(branch_diff _ hj).hasDerivAt.congr_of_eventuallyEq he,
      (branch_slope j hj).trans_lt (by norm_num)⟩
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  have hh : ∃ m, HasDerivAt I94 m x ∧ |m| < 0.04 := by
    rcases lt_or_gt_of_ne h₀ with h|h
    · obtain ⟨m,hm,hb⟩ := pos (-x) ⟨neg_pos.mpr h,by linarith only [hl]⟩ (fun i he => hn false i
        (by simp only [mirror,Bool.false_eq_true,if_false,←he,neg_neg]))
      have hd : HasDerivAt (fun y => -I94 (-y)) (-(m*(-1))) x :=
        (hm.comp x (hasDerivAt_id' x).neg).neg
      refine ⟨m,?_,hb⟩
      convert hd using 1
      · funext y
        rw [reference_odd,neg_neg]
      ring
    exact pos x ⟨h,hr⟩ (hn true)
  obtain ⟨m,hm,hb⟩ := hh
  exact ⟨hm.differentiableAt,by rwa [hm.deriv]⟩

theorem piece_limit (j : Fin 7) {F : Filter ℝ} {r : ℝ}
    (hr : r ∈ Icc (sourcePiece j).1 (sourcePiece j).2.1) (hF : F ≤ 𝓝 r)
    (hs : Ioo (sourcePiece j).1 (sourcePiece j).2.1 ∈ F) :
    Tendsto I94 F (𝓝 (Reference.branch (sourcePiece j) r)) := by
  have hc : Continuous (Reference.branch (sourcePiece j)) := by
    unfold Reference.branch
    exact (cheb_cont _ _).comp (by fun_prop)
  refine ((hc.tendsto r).mono_left hF).congr' ?_
  filter_upwards [hs] with w hw using (reference_cell j hw).symm

/-- Both one-sided limits of the benchmark at its switches, on either side of zero. The left limit is
    the value of the inner Chebyshev branch at its endpoint and the right limit that of the outer one. -/
theorem reference_limits (s : Bool) (i : Fin 6) :
    Tendsto (outward I94 s) (𝓝[<] (cut i)) (𝓝 (Reference.branch (sourcePiece i.castSucc) (cut i))) ∧
    Tendsto (outward I94 s) (𝓝[>] (cut i)) (𝓝 (Reference.branch (sourcePiece i.succ) (cut i))) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := junction i
  rw [reference_outward]
  refine ⟨piece_limit _ ⟨h₃.le,h₂.ge⟩ nhdsWithin_le_nhds ?_,
    piece_limit _ ⟨h₁.le,h₄.le⟩ nhdsWithin_le_nhds ?_⟩
  · rw [h₂]
    exact Ioo_mem_nhdsLT h₃
  rw [h₁]
  exact Ioo_mem_nhdsGT h₄

/-- The jump of the benchmark at `a_i` is the tabulated height up to `rounding i`. -/
theorem reference_height (s : Bool) (i : Fin 6) : ∃ u v : ℝ,
    Tendsto (outward I94 s) (𝓝[<] (cut i)) (𝓝 u) ∧ Tendsto (outward I94 s) (𝓝[>] (cut i)) (𝓝 v) ∧
    |(v-u)-target i| ≤ rounding i :=
  ⟨_,_,(reference_limits s i).1,(reference_limits s i).2,refHeight_error i⟩

/-! ### The origin -/
def alternate : ℕ → List ℝ → ℝ
| _, [] => 0
| n, a::as => a*(-1)^n + alternate (n+1) as

theorem cheb_left (as : List ℝ) (n : ℕ) : Reference.cheb n as (-1) = alternate n as := by
  induction as generalizing n with
  | nil => rfl
  | cons a as ih =>
    have h : Real.cos ((n:ℝ)*Real.pi) = (-1)^n := by
      simpa only [zero_add,Real.cos_zero,mul_one] using Real.cos_add_nat_mul_pi 0 n
    rw [Reference.cheb,alternate,ih,Real.arccos_neg_one,h]

theorem central_end : Reference.branch pc0 0 =
    1205398111879661672850163693885021/(2*10^68) := by
  have h : (2*(0:ℝ)-pc0.1-pc0.2.1)/(pc0.2.1-pc0.1) = -1 := by norm_num [pc0]
  rw [Reference.branch,h,cheb_left]
  norm_num [pc0,alternate]

/-- The stored decimals, extended by oddness, do not vanish at `0+`: the benchmark has one more
    (formal) discontinuity, at the origin, of size about 1.2e-35. -/
theorem reference_origin : I94 0 = 0 ∧
    Tendsto I94 (𝓝[>] 0) (𝓝 (1205398111879661672850163693885021/(2*10^68))) ∧
    Tendsto I94 (𝓝[<] 0) (𝓝 (-(1205398111879661672850163693885021/(2*10^68)))) ∧
    ¬ ContinuousAt I94 0 := by
  have h0 : (sourcePiece 0).1 = 0 := by
    change pc0.1 = 0
    norm_num [pc0]
  have h1 : 0 < (sourcePiece 0).2.1 := by
    change 0 < pc0.2.1
    norm_num [pc0]
  have hr : Tendsto I94 (𝓝[>] 0) (𝓝 (1205398111879661672850163693885021/(2*10^68))) := by
    rw [←central_end]
    refine piece_limit 0 ⟨h0.le,h1.le⟩ nhdsWithin_le_nhds ?_
    rw [h0]
    exact Ioo_mem_nhdsGT h1
  have hz : I94 0 = 0 := by rw [I94,Reference.odd,if_pos rfl]
  refine ⟨hz,hr,?_,?_⟩
  · have hn : Tendsto (fun y : ℝ => -y) (𝓝[<] 0) (𝓝[>] 0) := by
      simpa only [neg_zero] using tendsto_neg_nhdsLT (a:=(0:ℝ))
    refine (hr.comp hn).neg.congr fun y => ?_
    simp only [Function.comp_apply,reference_odd,neg_neg]
  intro hc
  have hh := tendsto_nhds_unique hr (hc.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hz] at hh
  norm_num at hh

end Wits.Gaussian.V14.Inward.Jumps.Printed

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E18Score
public import WitsBenchmark.E18Strip
public import WitsBenchmark.E18Panel

@[expose] public section

/-! Claim E.18. Square and strip tests of the static tables, reduced to finite node
values of the evaluator family. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
open Bernstein Bernstein.Tables Outer.Debit.Moving Outer.Debit.Moving.Trial
open V13.FixedPath hiding blend
open InnerPaper.Near.TrialGrid.Static
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

/-- Existing producer: `fun _ _ _ h => h.expands` (`Ellipse.expands`, V14NewGramEllipse). -/
def Expands : Prop := ∀ (M r : ℝ) (F : ℂ → ℂ), Ellipse M r F →
  Expansion M r (fun t => (F (Real.cos t)).re)

/-- A panel of phases in complex coordinates. -/
structure Chart (X : ℝ → ℝ) (U : Set ℂ) (I : Set ℝ) (r c h : ℝ) (pt : ℂ → ℂ) : Prop where
  radius : 1 < r
  smooth : Differentiable ℂ pt
  inside : ∀ z : ℂ, ‖z‖ ∈ Icc 1 r → pt (jouk z) ∈ U
  real : ∀ τ : ℝ, pt τ = (X (c+h*τ):ℂ)
  range : ∀ τ ∈ Icc (-1:ℝ) 1, X (c+h*τ) ∈ I

theorem Chart.ellipse {X : ℝ → ℝ} {U : Set ℂ} {I : Set ℝ} {r c h M : ℝ} {pt F : ℂ → ℂ}
    (ch : Chart X U I r c h pt) (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hM : ∀ x ∈ U, ‖F x‖ ≤ M) : Ellipse M r (fun τ => F (pt τ)) :=
  ⟨ch.radius,fun z hz => (hF.differentiableAt (hU.mem_nhds (ch.inside z hz))).comp (jouk z)
    (ch.smooth _),fun z hz => hM _ (ch.inside z ⟨by rw [hz]; exact ch.radius.le,hz.le⟩)⟩

theorem jouk_cell {z : ℂ} {q : ℝ} (hq : |q| ≤ 1.15) (hz : ‖z‖ ∈ Icc (1:ℝ) 5.8) :
    ‖(q:ℂ)*jouk z‖ ≤ 3.44 := by
  have hp : 0 < ‖z‖ := zero_lt_one.trans_le hz.1
  have h : ‖z‖+‖z‖⁻¹ ≤ 5.973 := by
    rw [←one_div,←le_sub_iff_add_le',div_le_iff₀ hp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2),hz.1]
  have hb : ‖jouk z‖ ≤ 2.9865 := by
    rw [jouk,norm_div,Complex.norm_ofNat]
    have hs := norm_add_le z z⁻¹
    rw [norm_inv] at hs
    linarith only [hs,h]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul hq hb (norm_nonneg _) (by norm_num)).trans (by norm_num)

/-- The finite node table of one static panel, in terms of the evaluator family. -/
structure StaticNodes {m : ℕ} (g : ℝ → Family (m+1)) (n l : ℕ) (c h q A B v : ℝ) (p : Fin m)
    (track : Fin (m+1) → Prop) : Prop where
  eta : ∀ j : ℕ, j ≤ n → ∃ y : ℝ, y^2 ≤ A ∧ |√(g (panel c h (node n j))).etaSq-y| ≤ 2.9e-13
  zeta : ∀ j : ℕ, j ≤ n → ∃ y : ℝ, y^2 ≤ B ∧ |√((g (panel c h (node n j))).zetaSq p)-y| ≤ 1.09e-12
  rows : ∀ i, track i → ∀ j : ℕ, j ≤ l → ∀ k : ℕ, k ≤ 24 → ∃ y : ℝ, |y| ≤ v ∧
    |givenRow true (g (panel c h (node l j))).fit (g (panel c h (node l j))).phase
      (g (panel c h (node l j))).shift ((g (panel c h (node l j))).cuts i.castSucc)
      ((g (panel c h (node l j))).cuts i.succ) ((g (panel c h (node l j))).cells i)
      (q*Real.cos (node 24 k))-y| ≤ 2.9e-13

theorem cos_unit (t : ℝ) : Real.cos t ∈ Icc (-1:ℝ) 1 := ⟨Real.neg_one_le_cos t,Real.cos_le_one t⟩

theorem place_blend (a b q z : ℝ) : place a b q z = blend a b (q*Real.cos z) := by
  rw [place,blend]; ring

section tests
variable {m : ℕ} {w : Force.Family m} {t : Trial m} {X : ℝ → ℝ} {I : Set ℝ} {pt : ℂ → ℂ}
  {u₁ u₂ B r c h : ℝ} {n l : ℕ}
  (E : Expands) (hq : Match w t X) {hg : t.shape.Good (box u₁ u₂) B} (hi : hg.Inner I)
  (ch : Chart X (box u₁ u₂) I r c h pt)
include E hq hi ch

theorem gradient_test {v : ℝ} (hN : ∀ j : ℕ, j ≤ n → ∃ y : ℝ, y^2 ≤ v ∧
      |√(t.family (X (panel c h (node n j)))).etaSq-y| ≤ 2.9e-13) :
    SquareTest n r c h v 3e-13 (fun s => Outer.Debit.TrialCost.score Reference.classical w.level
      (basic (w.nodes s) w.coeff (w.arg s))^2) := by
  let f : ℝ → ℝ := fun s => (t.shape.squareT B (pt (Real.cos s))).re
  have hx (s : ℝ) : X (panel c h s) ∈ I := ch.range _ (cos_unit s)
  have hp (s : ℝ) : pt (Real.cos s) = (X (panel c h s):ℂ) := ch.real _
  have hf (s : ℝ) : 0 ≤ f s := by
    obtain ⟨a,ha,he⟩ := t.squareT_real (x := X (panel c h s)) B fun i => by
      have := hq.width hg (hi.mem (hx s)) i
      rw [hq.nodes,hq.nodes] at this
      exact this.le
    simp only [f]
    rw [hp,he,Complex.ofReal_re]
    exact ha
  have hd (s : ℝ) : |(t.family (X (panel c h s))).etaSq-f s| ≤ 1e-30 := by
    have h₁ := (Complex.abs_re_le_norm _).trans (hi.square_omitted (hx s))
    rw [t.square_real,Complex.sub_re,Complex.ofReal_re,←hp] at h₁
    exact h₁
  refine ⟨f,fun s => √(f s),E _ _ _ (ch.ellipse (box_open _ _) hg.squareT_diff
    fun x hx => hg.squareT_bound hx),fun j hj => ?_,fun j _ => (Real.sq_sqrt (hf _)).symm,
    fun s _ => ?_⟩
  · obtain ⟨y,hy,he⟩ := hN j hj
    refine ⟨y,hy,?_⟩
    have h₀ : 0 ≤ (t.family (X (panel c h (node n j)))).etaSq := by
      rw [←hq.score hi (hx _)]; exact sq_nonneg _
    have h₁ := root_near h₀ (hf (node n j)) (hd _)
    rw [abs_le] at *
    constructor <;> linarith only [h₁.1,h₁.2,he.1,he.2]
  beta_reduce
  rw [hq.score hi (hx s)]
  exact hd s

theorem jump_test {v : ℝ} (p : Fin m) (hN : ∀ j : ℕ, j ≤ n → ∃ y : ℝ, y^2 ≤ v ∧
      |√((t.family (X (panel c h (node n j)))).zetaSq p)-y| ≤ 1.09e-12) :
    SquareTest n r c h v 1.1e-12 (jumpSum w.level w.nodes w.coeff w.arg p) := by
  let f : ℝ → ℝ := fun s => (t.shape.jumpT B p (pt (Real.cos s))).re
  have hx (s : ℝ) : X (panel c h s) ∈ I := ch.range _ (cos_unit s)
  have hp (s : ℝ) : pt (Real.cos s) = (X (panel c h s):ℂ) := ch.real _
  have hf (s : ℝ) : 0 ≤ f s := by
    obtain ⟨a,ha,he⟩ := t.jumpT_real (x := X (panel c h s)) B p
    simp only [f]
    rw [hp,he,Complex.ofReal_re]
    exact ha
  have hd (s : ℝ) : |(t.family (X (panel c h s))).zetaSq p-f s| ≤ 1e-30 := by
    have h₁ := (Complex.abs_re_le_norm _).trans (hi.jump_omitted p (hx s))
    rw [t.jumps_real,Complex.sub_re,Complex.ofReal_re,←hp] at h₁
    exact h₁
  refine ⟨f,fun s => √(f s),E _ _ _ (ch.ellipse (box_open _ _) (hg.jumpT_diff p)
    fun x hx => hg.jumpT_bound p hx),fun j hj => ?_,fun j _ => (Real.sq_sqrt (hf _)).symm,
    fun s _ => ?_⟩
  · obtain ⟨y,hy,he⟩ := hN j hj
    refine ⟨y,hy,?_⟩
    have h₀ : 0 ≤ (t.family (X (panel c h (node n j)))).zetaSq p := by
      rw [←hq.jumps hi (hx _),jumpSum]
      refine Finset.sum_nonneg fun k _ => ?_
      split
      · exact le_rfl
      exact mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg ..) (sq_nonneg _)
    have h₁ := root_near h₀ (hf (node n j)) (hd _)
    rw [abs_le] at *
    constructor <;> linarith only [h₁.1,h₁.2,he.1,he.2]
  rw [hq.jumps hi (hx s)]
  exact hd s

variable {A E' K L V R : ℕ}

theorem strip_test (hc : t.check A E' K L V = true) (hs : Scale t A E' K L V u₁ u₂ B)
    {i : Fin (m+1)} (hk : stripCheck t.a t.b A R (t.cells i) = true) (hR : (R:ℝ)/10+14.4 ≤ B)
    (hu : u₂ ≤ 0.8) {q v : ℝ} (hw : |q| ≤ 1.15)
    (hN : ∀ j : ℕ, j ≤ l → ∀ k : ℕ, k ≤ 24 → ∃ y : ℝ, |y| ≤ v ∧
      |givenRow true (t.family (X (panel c h (node l j)))).fit (X (panel c h (node l j)))
        (t.family (X (panel c h (node l j)))).shift (t.cuts i.castSucc) (t.cuts i.succ)
        (t.cells i) (q*Real.cos (node 24 k))-y| ≤ 2.9e-13) :
    StripTest l r c h q v (fun s => w.nodes s i.castSucc) (fun s => w.nodes s i.succ)
      (fun s => w.slope s i) := by
  let g : ℝ → ℝ → ℝ := fun s z => (t.shape.rowT B i (pt (Real.cos s)) (q*Real.cos z)).re
  have hx (s : ℝ) : X (panel c h s) ∈ I := ch.range _ (cos_unit s)
  have hp (s : ℝ) : pt (Real.cos s) = (X (panel c h s):ℂ) := ch.real _
  have hz (z : ℝ) : |q*Real.cos z| ≤ 1.15 := by
    rw [abs_mul]
    exact (mul_le_mul hw (Real.abs_cos_le_one z) (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
  have hd (s z : ℝ) : |givenRow true (t.family (X (panel c h s))).fit (X (panel c h s))
      (t.family (X (panel c h s))).shift (t.cuts i.castSucc) (t.cuts i.succ)
      (t.cells i) (q*Real.cos z)-g s z| ≤ 1e-37 := by
    have h₁ := (Complex.abs_re_le_norm _).trans
      (Trial.strip_omitted hc hs hg hk hR hu hi (hx s) (hz z))
    rw [t.row_real,Complex.sub_re,Complex.ofReal_re,←hp] at h₁
    exact h₁
  refine ⟨g,fun z _ => ?_,fun j _ => ?_,fun j hj k hk' => ?_,fun s _ z _ => ?_⟩
  · refine E _ _ (fun τ => t.shape.rowT B i (pt τ) (q*Real.cos z)) (ch.ellipse
      (F := fun x => t.shape.rowT B i x (q*Real.cos z)) (box_open _ _) ?_ fun x hx => ?_)
    · have h₁ := (hg.rowT_holo i).2 (q*Real.cos z)
      exact h₁.mono fun x hx => ⟨hx,mem_univ _⟩
    exact Trial.strip_phase_bound hc hs hg hk hR hu hx (hz z)
  · set x : ℝ := X (panel c h (node l j)) with hx'
    have hU : (x:ℂ) ∈ box u₁ u₂ := hi.mem (hx _)
    have h₁ : Ellipse 1e5 5.8 (fun ζ => t.rowZ B i x (q*ζ)) := by
      refine ⟨by norm_num,fun z _ => ?_,fun z hz => ?_⟩
      · exact ((Trial.rowZ_diff hg i hU).comp ((differentiable_const _).mul differentiable_id))
          (jouk z)
      exact Trial.strip_cell_bound hc hs hg hk hR hu hU
        (jouk_cell hw ⟨by rw [hz]; norm_num,hz.le⟩)
    have h₂ := E _ _ _ h₁
    refine Eq.mp (congrArg _ (funext fun z => ?_)) h₂
    simp only [g]
    rw [hp,←Complex.ofReal_mul,t.rowZ_real]
  · obtain ⟨y,hy,he⟩ := hN j hj k hk'
    refine ⟨y,hy,?_⟩
    have h₁ := hd (node l j) (node 24 k)
    rw [abs_le] at *
    constructor <;> linarith only [h₁.1,h₁.2,he.1,he.2]
  have h₁ := hq.slope hi (hx s) i (q*Real.cos z)
  rw [place_blend]
  beta_reduce
  rw [h₁]
  exact (hd s z).trans (by norm_num)

end tests

end Wits.Gaussian.V14.Interpolation.Extension

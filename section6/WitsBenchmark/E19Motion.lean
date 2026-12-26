/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E19Own
public import WitsBenchmark.CP57AllMotion_T

@[expose] public section

/-! The motion test of E.22 (`Common.Shell.MotionTest`) from the displacement table of OWN rows at the local family.
The test speaks about the actual displaced cells `state θ c`; for `Moved` cuts these are the cells of `localTrial` at
the displacement `diffcut c θ`. The margin test 431, 911 (the one of the original panel) is enough: at the sharp scale
0.995 it pays 0.042, 0.090 where the motion test asks 0.021, 0.064. The ratio test 60, 85 is not needed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 MovingPanels
open Moving Moving.Matrix
open Reference (classical)
open Moving.Matrix.Translate (nodeLocal coversLocal)
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {θ : ℝ} {c : Cut → ℝ}

/-- The displaced cells are the trial cells of the local family. -/
theorem state_eq (hc : Moved c (refcut θ)) :
    state θ c = Trial.localTrial θ (diffcut c θ) := by
  have hz : ∀ j : Cut, (∀ i, Trial.idx longSel i ≠ j) → displacement j = 0 := by decide +kernel
  have key (j : Cut) : c j-refcut θ j = Trial.speed longSel (diffcut c θ) j := by
    by_cases h : ∃ i, Trial.idx longSel i = j
    · obtain ⟨i,rfl⟩ := h
      rw [Trial.at_free Trial.long_inj,←Trial.long_indices i]
      rfl
    rw [Trial.speed,dif_neg h]
    refine abs_nonpos_iff.mp ((hc.2.2 j).trans ?_)
    rw [Rows.coord,hz j (fun i hi => h ⟨i,hi⟩)]
    norm_num
  funext i
  simp only [state,Trial.localTrial,Trial.state,V13.Flow.Cell.mk.injEq]
  exact ⟨trivial,trivial,key _,key _,rfl,rfl⟩

/-- `source_remainders` with the finite sums on the larger side. -/
theorem reverse_remainders (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) :
    (∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t,
      K p θ c t a ≤ fieldProduct p θ c t a + quadratureCost θ c) ∧
    (∀ a ∈ Icc (0:ℝ) 1, fieldSquare p θ c a ≤ normG p θ c a ^ 2 + quadratureCost θ c) := by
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
    have he : ∀ i j, |mixed p C longSel A lam t a i j - sumPanel p θ c t a i j| ≤ 1e-25 := by
      intro i j
      unfold mixed sumPanel
      rw [add_sub_add_right_eq_sub]
      exact pair_rule (by decide) (fun k => (hw.moved ht' k).1) (from_columns hp hw ht' hcol hg) i j
    rw [product_exact hp hθ hc ha',K,Moving.Matrix.mixed_eq hp r ha' lam_pos hq,quadratureCost,hx]
    exact form_error x _ _ he
  intro a ha
  have ht : (1:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hg := physical_analytic hp hθ hc ht ha
  have he : ∀ i j, |sumGram p θ c a i j - squares p C longSel A lam 1 a i j| ≤ 1e-25 := by
    intro i j
    rw [abs_sub_comm]
    exact pair_rule (by decide) (fun k => (hw.moved ht k).1) (from_columns hp hw ht hg hg) i j
  rw [square_exact hp hθ hc ha,normG,Moving.Matrix.square_eq hp r ha lam_pos hq ht,quadratureCost,hx]
  exact form_error x _ _ he

/-- The margin 431, 911 of the rows at the sharp scale 0.995 of the local family. -/
theorem own_boundM {P : Panel} (h : checked P 11 431 911 = true) (f l v : Fin 11 → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hl : ∀ i, 0 ≤ l i) (hs : ∀ i, 0.995*f i ≤ (l i)^2) :
    debit 0.042 0.090 f v ≤ form (MovingPanels.lower P) (magnitude l v) -
      form (MovingPanels.upper P) (magnitude l v)/0.032 := by
  apply le_trans _ (original_test h (magnitude l v)
    (fun i => mul_nonneg (hl i) (abs_nonneg _)))
  exact apply_scales hf hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The motion test from the Gram inequalities of own rows. -/
theorem motion_of_forms (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026) (hc : Moved c (refcut θ))
    (rows : List (List Int))
    (hk : checked (own panel_local_0 rows) 11 431 911 = true)
    (f : Forms p (own panel_local_0 rows) lam (diffcut c θ) (Trial.localTrial θ (diffcut c θ))) :
    MotionTest p θ c := by
  rw [←state_eq hc] at f
  intro t ht a ha b hb
  obtain ⟨hK,hG⟩ := reverse_remainders hp hθ hc
  have h₁ := (f.1 t ht a ha).trans (hK t ht a ha)
  have hb' := Ioo_subset_Icc_self hb
  have h₂ := hG b hb'
  have h₃ : normG p θ c b ^ 2 ≤ form (MovingPanels.upper (own panel_local_0 rows)) (magnitude lam (diffcut c θ)) :=
    f.2 b hb'
  have h₄ := own_boundM hk (nodal p θ) lam (diffcut c θ) (fun _ => gaussianPDFReal_nonneg ..)
    (fun i => (lam_pos i).le) (fun i => (scale_lower hp hθ i).le)
  rw [parts] at h₄
  have hq := total_quadrature hp hθ c
  have hV : (V p θ c)^2 = (part p θ c false)^2+(part p θ c true)^2 := Real.sq_sqrt (by positivity)
  rw [hV] at hq
  have hn := sq_nonneg (normG p θ c b)
  norm_num at h₄ hq ⊢
  linarith only [h₁,h₂,h₃,h₄,hq,hn,sq_nonneg (part p θ c false),sq_nonneg (part p θ c true)]

/-- The motion window Z0 with own rows. -/
structure MotionWindow (rows : List (List Int)) : Prop where
  margin : checked (own panel_local_0 rows) 11 431 911 = true
  table : ∀ θ : ℝ, |θ-phase| ≤ 0.00026 → ∀ v : Fin 11 → ℝ, Long v →
    Moving.Matrix.Translate.Table classical (own panel_local_0 rows) lam longSel (Trial.localTrial θ v) (θ-phase) nodeLocal phase 11 140

/-- The motion consumer. `Long` is needed: `Moved` alone allows 0.160 at the middle cuts, the table 0.065 to 0.100. -/
theorem MotionWindow.motion {rows : List (List Int)} (h : MotionWindow rows)
    (hθ : |θ-phase| ≤ 0.00026) (hc : Moved c (refcut θ)) (hv : Long (diffcut c θ)) :
    MotionTest classical θ c :=
  motion_of_forms rfl hθ hc rows h.margin
    (Moving.Matrix.formsLocal rfl (hθ.trans (by norm_num)) hv rows
      (coversLocal rfl (hθ.trans (by norm_num)) hv rows (h.table θ hθ _ hv)))

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

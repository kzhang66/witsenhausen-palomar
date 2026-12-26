/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E18Norms
public import WitsBenchmark.E18Terms

@[expose] public section

/-! Claim E.18. The squared score, the jump sum and the static slope of the two trial
families are the functionals of the evaluator. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
open Bernstein Bernstein.Tables Outer.Debit.Moving Outer.Debit.Moving.Trial
open V13.FixedPath hiding blend
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A source integral, cell by cell, for a function given separately on every cell. -/
theorem source_cells {m : ℕ} {a : Fin (m+2) → ℝ} {L : ℝ} (h0 : a 0 = -L)
    (hL : a (Fin.last (m+1)) = L) (ha : ∀ i : Fin (m+1), a i.castSucc < a i.succ)
    {H : ℝ → ℝ} {G : Fin (m+1) → ℝ → ℝ}
    (hH : ∀ i, ∀ s ∈ Ioc (a i.castSucc) (a i.succ), H s = G i s)
    (hG : ∀ i, ContinuousOn (G i) (Icc (a i.castSucc) (a i.succ))) :
    ∫ s, H s ∂(mu Reference.classical L) = ∑ i : Fin (m+1), ∫ z in (-1:ℝ)..1,
      Bernstein.Tables.density (a i.castSucc) (a i.succ) z*G i (blend (a i.castSucc) (a i.succ) z) := by
  have hm : StrictMono a := Fin.strictMono_iff_lt_succ.mpr ha
  let J : ℝ → ℝ := fun s => H s*Central.dens Reference.classical s
  have hv : ((⟨Reference.classical.σ^2,sq_nonneg _⟩ : NNReal)) ≠ 0 := by
    intro h
    have h' := congrArg NNReal.toReal h
    change (5:ℝ)^2 = 0 at h'
    norm_num at h'
  have h₁ : ∫ s, H s ∂(mu Reference.classical L) = ∫ s in (-L)..L, J s := by
    have hle : -L ≤ L := by
      rw [←h0,←hL]; exact hm.monotone (Fin.zero_le _)
    rw [mu,←integral_indicator measurableSet_Icc,Parameters.source,
      integral_gaussianReal_eq_integral_smul hv,intervalIntegral.integral_of_le hle,
      ←integral_Icc_eq_integral_Ioc,←integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Icc (-L) L
    · simp only [indicator_of_mem hs,smul_eq_mul,J,Central.dens]
      ring
    simp only [indicator_of_notMem hs,smul_zero]
  have hi (i : Fin (m+1)) : IntervalIntegrable J volume (a i.castSucc) (a i.succ) ∧
      ∫ s in a i.castSucc..a i.succ, J s = ∫ z in (-1:ℝ)..1,
        Bernstein.Tables.density (a i.castSucc) (a i.succ) z*G i (blend (a i.castSucc) (a i.succ) z) := by
    have he : ∀ s ∈ Ioc (a i.castSucc) (a i.succ), G i s*
        Central.dens Reference.classical s = J s := fun s hs => by
      simp only [J]; rw [hH i s hs]
    constructor
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ha i).le]
      exact ((((hG i).mul dens_cont.continuousOn).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self).congr_fun he measurableSet_Ioc
    rw [intervalIntegral.integral_of_le (ha i).le,←setIntegral_congr_fun measurableSet_Ioc he,
      ←intervalIntegral.integral_of_le (ha i).le,cell_integral (ha i)]
    refine intervalIntegral.integral_congr fun z _ => ?_
    beta_reduce
    rw [density_dens]
    ring
  let b : ℕ → ℝ := fun k => if h : k < m+2 then a ⟨k,h⟩ else 0
  have hb (i : Fin (m+1)) : b i.val = a i.castSucc ∧ b (i.val+1) = a i.succ := by
    constructor
    · exact dif_pos (show i.val < m+2 by omega)
    · exact dif_pos (show i.val+1 < m+2 by omega)
  have h₂ := intervalIntegral.sum_integral_adjacent_intervals (f := J) (μ := volume) (a := b)
    (n := m+1) fun k hk => by
      have h := (hi ⟨k,hk⟩).1
      rw [←(hb ⟨k,hk⟩).1,←(hb ⟨k,hk⟩).2] at h
      exact h
  have hb0 : b 0 = -L := by rw [←h0]; exact dif_pos (by omega)
  have hbn : b (m+1) = L := by rw [←hL]; exact dif_pos (by omega)
  rw [h₁,←hb0,←hbn,←h₂,Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hb i).1,(hb i).2]
  exact (hi i).2

/-- The nominal policy on one cell. -/
theorem basic_cell {m : ℕ} {a : Fin (m+2) → ℝ} {P : Fin (m+1) → Outer.Polynomial} {x : ℝ}
    (ha : ∀ i : Fin (m+1), a i.castSucc < a i.succ) (i : Fin (m+1)) {s : ℝ}
    (hs : s ∈ Ioc (a i.castSucc) (a i.succ)) : basic a P x s = u a P x i s := by
  have hm : StrictMono a := Fin.strictMono_iff_lt_succ.mpr ha
  unfold basic assemble
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hs _
  · intro j _ hj
    refine indicator_of_notMem (fun hc => ?_) _
    rcases lt_or_gt_of_ne hj with hj|hj
    · have := hm.monotone (Fin.castSucc_lt_iff_succ_le.mp (show j.castSucc < i.castSucc from hj))
      linarith only [this,hc.2,hs.1]
    · have := hm.monotone (Fin.castSucc_lt_iff_succ_le.mp (show i.castSucc < j.castSucc from hj))
      linarith only [this,hc.1,hs.2]
  · intro hn
    exact absurd (Finset.mem_univ i) hn

namespace Match
variable {m : ℕ} {q : Force.Family m} {t : Trial m} {X : ℝ → ℝ} {U : Set ℂ} {B θ : ℝ} {I : Set ℝ}

/-- The static slope is the row of the evaluator, for every real cell coordinate. -/
theorem slope_row (hq : Match q t X) {h : t.shape.Good U B} (hi : h.Inner I) (hx : X θ ∈ I)
    (i : Fin (m+1)) (z : ℝ) :
    ((q.slope θ i (blend (q.nodes θ i.castSucc) (q.nodes θ i.succ) z):ℝ):ℂ) =
      t.shape.rowC i (X θ) z := by
  rw [hq.slope hi hx,t.row_real]

theorem slope_cont (hq : Match q t X) {h : t.shape.Good U B} (hi : h.Inner I) (hx : X θ ∈ I)
    (i : Fin (m+1)) :
    ContinuousOn (q.slope θ i) (Icc (q.nodes θ i.castSucc) (q.nodes θ i.succ)) := by
  have hw := hq.width h (hi.mem hx) i
  set l := q.nodes θ i.castSucc
  set r := q.nodes θ i.succ
  have hp : 0 < r-l := by linarith only [hw]
  let e : ℝ → ℝ := fun s => 2*(s-l)/(r-l)-1
  have he : Continuous e := by unfold e; fun_prop
  have hb (s : ℝ) : blend l r (e s) = s := by
    simp only [e,blend]
    field_simp
    ring
  have hm : MapsTo e (Icc l r) (Icc (-1) 1) := fun s hs => by
    have h₁ : 0 ≤ 2*(s-l)/(r-l) := div_nonneg (by linarith only [hs.1]) hp.le
    have h₂ : 2*(s-l)/(r-l) ≤ 2 := (div_le_iff₀ hp).mpr (by linarith only [hs.2])
    constructor <;> simp only [e] <;> linarith only [h₁,h₂]
  refine (Complex.continuous_re.comp_continuousOn ((hi.rowC_cont hx i).comp he.continuousOn
    hm)).congr fun s _ => ?_
  have h₁ := hq.slope_row hi hx i (e s)
  change ((q.slope θ i (blend l r (e s)):ℝ):ℂ) = _ at h₁
  rw [hb] at h₁
  simp only [Function.comp_apply]
  rw [←h₁,Complex.ofReal_re]

/-- The squared score. -/
theorem score (hq : Match q t X) {h : t.shape.Good U B} (hi : h.Inner I) (hx : X θ ∈ I) :
    Outer.Debit.TrialCost.score Reference.classical q.level
      (basic (q.nodes θ) q.coeff (q.arg θ))^2 = (t.family (X θ)).etaSq := by
  have hw := hq.width h (hi.mem hx)
  rw [Outer.Debit.TrialCost.score,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  change ∫ s, (gradient (mu Reference.classical q.level) id
    (basic (q.nodes θ) q.coeff (q.arg θ)) 0 0.04 s)^2 ∂(mu Reference.classical q.level) = _
  rw [source_cells (G := fun i s => (q.slope θ i s)^2) (q.ends θ).1 (q.ends θ).2 hw ?_
    fun i => (hq.slope_cont hi hx i).pow 2]
  · rw [Family.etaSq,Family.exactMaterial]
    refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr fun z _ => ?_
    beta_reduce
    rw [hq.slope hi hx,hq.nodes,hq.nodes]
    rfl
  intro i s hs
  have h₁ := basic_cell (P := q.coeff) (x := q.arg θ) hw i hs
  simp only [gradient,h₁]
  rfl

theorem jump (hq : Match q t X) {h : t.shape.Good U B} (hi : h.Inner I) (hx : X θ ∈ I)
    (k : Fin m) : q.jump θ k = (t.family (X θ)).jump (t.family (X θ)).fit k := by
  have h₁ : blend (q.nodes θ k.castSucc.castSucc) (q.nodes θ k.castSucc.succ) 1 =
      q.nodes θ k.succ.castSucc := by
    rw [blend,Fin.succ_castSucc]; ring
  have h₂ : blend (q.nodes θ k.succ.castSucc) (q.nodes θ k.succ.succ) (-1) =
      q.nodes θ k.succ.castSucc := by rw [blend]; ring
  have h₃ := hq.price hi hx k.castSucc 1
  have h₄ := hq.price hi hx k.succ (-1)
  rw [h₁] at h₃
  rw [h₂] at h₄
  rw [Family.jump,←h₃,←h₄]
  rfl

/-- The weighted jumps away from the pinned cut. -/
theorem jumps (hq : Match q t X) {h : t.shape.Good U B} (hi : h.Inner I) (hx : X θ ∈ I)
    (p : Fin m) :
    InnerPaper.Near.TrialGrid.Static.jumpSum q.level q.nodes q.coeff q.arg p θ =
      (t.family (X θ)).zetaSq p := by
  rw [InnerPaper.Near.TrialGrid.Static.jumpSum,Family.zetaSq,Family.boundary,Family.freeCuts,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = p
  · rw [if_pos hk,if_neg (not_not.mpr hk)]
  rw [if_neg hk,if_pos hk]
  change Central.dens Reference.classical (q.nodes θ k.succ.castSucc)*q.jump θ k^2 = _
  rw [hq.jump hi hx,hq.nodes,dens_classical,Family.edgeTerm,if_pos rfl]
  rfl

end Match

end Wits.Gaussian.V14.Interpolation.Extension

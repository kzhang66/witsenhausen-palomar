/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP66SourceData_T

@[expose] public section

/-! Transfer E.18 full nominal jump and extended-cell hypotheses to the
strictly smaller moving set of E.19. No numerical threshold is inferred
from a bound on a subset. All indices of interior cuts are zero based. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Trial
open Central Parameters V13.FixedPath
set_option maxHeartbeats 15000000
set_option maxRecDepth 45000
set_option Elab.async false
set_option autoImplicit false

variable {p : Parameters} {m n : ℕ} {sel : Fin n → Fin m} {c : Fin n → ℝ}
    {a : Fin (m+2) → ℝ} {P : Fin (m+1) → Outer.Polynomial} {t L η ζ : ℝ}
    {pin : Fin m} {tracked : Fin (m+1) → Prop}

structure FullRows (p : Parameters) (L : ℝ) (a : Fin (m+2) → ℝ)
    (P : Fin (m+1) → Outer.Polynomial) (t : ℝ) (pin : Fin m)
    (tracked : Fin (m+1) → Prop) (η ζ : ℝ) : Prop where
  gradient : TrialCost.score p L (basic a P t) < η
  jumps : (∑ i : Fin m, if i = pin then 0 else
    dens p (a i.succ.castSucc) * staticJump p L a P t i ^ 2) < ζ ^ 2
  strip : ∀ i, tracked i → ∀ x ∈ Icc (a i.castSucc-0.45) (a i.succ+0.45),
    |staticSlope p L a P t i x| < 5e-11

theorem FullRows.select (h : FullRows p L a P t pin tracked η ζ)
    (hi : Function.Injective sel) (hp : ∀ j, sel j ≠ pin)
    (hc : ∀ j, c j = a (idx sel j)) (ht : ∀ i, mobile sel i → tracked i) :
    StaticChecks p L a P t sel c η ζ := by
  refine ⟨h.gradient.le,?_,fun i hm x hx => (h.strip i (ht i hm) x hx).le⟩
  let f (i : Fin m) := if i = pin then 0 else
    dens p (a i.succ.castSucc) * staticJump p L a P t i ^ 2
  have hh : (∑ i ∈ Finset.univ.image sel, f i) ≤ ∑ i, f i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro j _ _
    unfold f
    split
    · exact le_rfl
    exact mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)
  rw [Finset.sum_image hi.injOn] at hh
  refine le_trans ?_ (hh.trans h.jumps.le)
  apply Finset.sum_le_sum
  intro j _
  unfold f
  rw [if_neg (hp j),hc j]
  exact le_rfl

theorem short_mobile :
    ∀ i : Fin 12, mobile shortSel i ↔ i ≠ 0 ∧ i ≠ 11 := by
  unfold mobile
  decide +kernel

theorem wide_mobile : ∀ i : Fin 13, mobile longSel i := by
  unfold mobile
  decide +kernel

theorem short_full (θ : ℝ)
    (h : FullRows p 44 (short θ) Arc.cells (Arc.argument θ) 5
      (fun i => i ≠ 0 ∧ i ≠ 11) η ζ) :
    StaticChecks p 44 (short θ) Arc.cells (Arc.argument θ) shortSel (shortCuts θ) η ζ := by
  have hi : ∀ i j, shortSel i = shortSel j → i = j := by decide +kernel
  have hj : ∀ i, Rows.Twelve.free i = idx shortSel i := by decide +kernel
  exact h.select (sel:=shortSel) (fun i j => hi i j) (by decide +kernel)
    (fun i => congrArg (short θ) (hj i)) (fun i => (short_mobile i).mp)

theorem wide_full (θ : ℝ)
    (h : FullRows p 49.4 (wide θ) Wide13.cells (Wide13.argument θ) 6
      (fun _ => True) η ζ) :
    StaticChecks p 49.4 (wide θ) Wide13.cells (Wide13.argument θ) longSel (wideCuts θ) η ζ :=
  h.select (sel:=longSel) long_inj (by decide +kernel)
    (fun i => congrArg (wide θ) (long_indices i)) (by intros;trivial)

end Wits.Gaussian.V14.Outer.Debit.Moving.Trial
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference V13.FixedPath Link Remote
open Outer.Debit Moving Moving.Trial
set_option maxHeartbeats 15000000
set_option maxRecDepth 45000
set_option Elab.async false
set_option autoImplicit false

def full12 (t η ζ : ℝ) :=
  FullRows classical 44 (Moving.Trial.short t) Outer.Arc.cells (Outer.Arc.argument t) 5
    (fun i => i ≠ 0 ∧ i ≠ 11) η ζ

def full13 (t : ℝ) :=
  FullRows classical 49.4 (Moving.Trial.wide t) Outer.Wide13.cells (Outer.Wide13.argument t) 6
    (fun _ => True) 3e-12 3e-12

theorem full_to_arc
    (first : ∀ t ∈ Icc (0:ℝ) phase, full12 t 1e-12 1e-11)
    (next : ∀ t ∈ Icc phase (phase+0.070), full12 t 3e-12 3e-12)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) (phase+0.070)) :
    StaticChecks classical 44 (Moving.Trial.short t) Outer.Arc.cells (Outer.Arc.argument t)
      shortSel (shortCuts t) (arcEta t) (arcZeta t) := by
  apply short_full
  rcases le_or_gt t phase with h|h
  · rw [arcEta,arcZeta,if_pos h,if_pos h]
    exact first t ⟨ht.1,h⟩
  rw [arcEta,arcZeta,if_neg (not_le.mpr h),if_neg (not_le.mpr h)]
  exact next t ⟨h.le,ht.2⟩

theorem full_to_wide (rows : ∀ t, |t-phase| ≤ 0.12 → full13 t)
    (t : ℝ) (ht : |t-phase| ≤ 0.12) :
    StaticChecks classical 49.4 (Moving.Trial.wide t) Outer.Wide13.cells (Outer.Wide13.argument t)
      longSel (wideCuts t) 3e-12 3e-12 :=
  wide_full t (rows t ht)

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end

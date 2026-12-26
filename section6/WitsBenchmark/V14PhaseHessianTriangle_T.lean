/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14PhaseHessianWeightsFixed

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Phase.Hessian
open V13.FixedPath V11 V13.Flow Ellipse
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000

/-- The seam density divided by the cut scale is between 0.9958 and
    1.0042 times that same scale. This interval is uniform in the test motion. -/
def fixedSeam (k : Fin 11) : Parts :=
  dividePositive (scalePositive (singleton (lambdaN k*matrixUnit)) 9958 10042)
    (10000*lambdaUnit) (10000*lambdaUnit)

theorem fixedSeam_captures {θ : ℝ} {v : Fin 14 → ℝ}
    (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (k : Fin 11) :
    captures (fixedSeam k) (sourcePdf (seamPoint θ v (adjacent k))/lam k*matrixUnit) := by
  have hj : ∀ l, (adjacent l).succ.castSucc = freeIndex l := by decide +kernel
  rw [seamPoint,hj k]
  let f := sourcePdf (displaced θ v (freeIndex k))
  have hf : 0.9958*lam k^2 ≤ f ∧ f ≤ 1.0042*lam k^2 := (moved_cut_box ht hv k).2.2.2
  let y := 10000*f/(lam k)^2
  have hs := sq_pos_of_pos (lam_pos k)
  have hl : ((9958:ℕ):ℝ) ≤ y := by
    unfold y
    rw [le_div_iff₀ hs]
    norm_num
    linarith only [hf.1]
  have hh : y ≤ ((10042:ℕ):ℝ) := by
    unfold y
    rw [div_le_iff₀ hs]
    norm_num
    linarith only [hf.2]
  have he : f/lam k*matrixUnit = ((lambdaN k*matrixUnit:ℕ):ℝ)*y / ((10000*lambdaUnit:ℕ):ℝ) := by
    have hp := lam_scale_pos
    have hq : (0:ℝ) < lambdaN k := by exact_mod_cast lam_num_pos k
    unfold y lam
    push_cast
    field_simp
  change captures (fixedSeam k) (f/lam k*matrixUnit)
  rw [he]
  have hnum : captures (singleton (lambdaN k*matrixUnit)) ((lambdaN k*matrixUnit:ℕ):ℝ) :=
    capture_between le_rfl le_rfl
  exact captures_divide (captures_scale hnum hl hh)
    (by norm_num [lambdaUnit] : 0 < 10000*lambdaUnit) le_rfl le_rfl

structure Columns where
  gradient : Fin 13 → Fin 48 → Fin 11 → Parts
  seam : Fin 11 → Fin 11 → Parts

def Columns.book (c : Columns) : Book :=
  ⟨c.gradient,fixedQ,fun k l => partsProduct (fixedSeam k) (c.seam k l)⟩

/-- Unweighted column enclosures. No weight or seam density input remains. -/
structure ColumnCover (θ : ℝ) (v w : Fin 14 → ℝ) (c : Columns) : Prop where
  gradient : ∀ i j l, pair (c.gradient i j l)
    (rawNodes θ v w i j l*matrixUnit) (errorPad*matrixUnit)
  seam : ∀ k l, pair (c.seam k l)
    (rawSeamColumn θ w k l*matrixUnit) (seamPad k l*matrixUnit)

theorem cover_columns {θ : ℝ} {v w : Fin 14 → ℝ} {c : Columns}
    (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hc : ColumnCover θ v w c) : Cover θ v w c.book := by
  refine ⟨hc.gradient,fixedQ_captures ht hv,?_⟩
  intro k l
  have hs : captures (fixedSeam k)
      (sourcePdf (seamPoint θ v (adjacent k))/lam k*1*matrixUnit) := by
    rw [mul_one]
    exact fixedSeam_captures ht hv k
  simpa only [Columns.book,abs_one,one_mul] using pair_mul hs (hc.seam k l)

theorem square_symm (b : Book) (k l : Fin 11) : b.square k l = b.square l k := by
  unfold Book.square
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.mul_comm (Engine.upper (b.gradient i j k)) (Engine.upper (b.gradient i j l))]

/-- The Gram ledger has 66 unordered pairs. Both archived entries are
    respected, even when their rounded values differ. -/
structure TriangularChecks (b : Book) : Prop where
  gram : ∀ k l, k ≤ l → (b.square k l:ℤ) ≤
    min (get11 outerN k l * matrixUnit * massUnit160) (get11 outerN l k * matrixUnit * massUnit160)
  lower : ∀ k l, get11 crossLo k l * matrixUnit ≤ lowZ (b.load k l)
  higher : ∀ k l, highZ (b.load k l) ≤ get11 crossHi k l * matrixUnit

theorem ledger_iff {b : Book} : Ledger b ↔ TriangularChecks b := by
  constructor
  · intro h
    refine ⟨fun k l _ => le_min (h.gram k l) ?_,h.lower,h.higher⟩
    rw [square_symm]
    exact h.gram l k
  intro h
  refine ⟨?_,h.lower,h.higher⟩
  intro k l
  rcases le_total k l with hkl|hlk
  · exact (h.gram k l hkl).trans (min_le_left _ _)
  rw [square_symm]
  exact (h.gram l k hlk).trans (min_le_right _ _)

def ColumnTests (θ : ℝ) (v : Fin 14 → ℝ) :=
  ∀ x ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) x,
    ∃ c : Columns, ColumnCover θ (along v x) (along v a) c ∧ TriangularChecks c.book

theorem inclusions_of_columns {θ : ℝ} {v : Fin 14 → ℝ}
    (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (h₇ : v 7 = 0) (hc : ColumnTests θ v) : allInclusions θ v := by
  apply all_inclusions_of_grid ht hv h₇
  intro x hx a ha
  obtain ⟨c,hh,hd⟩ := hc x hx a ha
  exact certified (cover_columns ht (along_small hv hx) hh) (ledger_iff.mpr hd)

end Wits.Gaussian.V14.Phase.Hessian


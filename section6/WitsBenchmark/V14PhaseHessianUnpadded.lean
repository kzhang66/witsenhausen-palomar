/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseHessianTriangle_T

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Phase.Hessian
open V13.FixedPath V11 V13.Flow Ellipse
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000

/-- Outward integer rounding on the common 2^112 scale. -/
def nodeBuffer := matrixUnit/10^9 + 1
def deltaBuffer (k : Fin 11) :=
  13*matrixUnit*lambdaUnit/(100*10^9*lambdaN k) + 1
def seamBuffer (k l : Fin 11) :=
  2*nodeBuffer + if l=k then deltaBuffer k else 0

theorem node_pad : errorPad * matrixUnit ≤ (nodeBuffer:ℝ) := by
  norm_num [errorPad,nodeBuffer,matrixUnit]

theorem delta_pad (k : Fin 11) :
    0.13 * errorPad / lam k * matrixUnit ≤ (deltaBuffer k:ℝ) := by
  have hp := lam_scale_pos
  have hq : (0:ℝ) < lambdaN k := by exact_mod_cast lam_num_pos k
  have hd : 0 < 100*10^9*lambdaN k := Nat.mul_pos (by decide) (lam_num_pos k)
  rw [deltaBuffer,Nat.cast_add,Nat.cast_one]
  refine le_trans ?_ (div_floor _ hd).2
  rw [errorPad,lam]
  push_cast
  apply le_of_eq
  field_simp
  ring

theorem seam_pad (k l : Fin 11) :
    seamPad k l * matrixUnit ≤ (seamBuffer k l:ℝ) := by
  unfold seamPad seamBuffer
  split_ifs
  · push_cast
    linarith only [node_pad,delta_pad k]
  push_cast
  linarith only [node_pad]

def extendBy (a : Parts) (n : ℕ) := normalized (addRaw a ⟨0,n,n,0⟩)

theorem extend_pair {a : Parts} {n : ℕ} {x e : ℝ}
    (hx : bounds a x) (he : 0 ≤ e) (hn : e ≤ n) :
    pair (extendBy a n) x e := by
  have hs : bounds ⟨0,n,n,0⟩ e := by
    simp only [bounds,below,above,Nat.cast_zero,zero_sub,sub_zero]
    exact ⟨(neg_nonpos.mpr (Nat.cast_nonneg _)).trans he,hn⟩
  have ht : bounds ⟨0,n,n,0⟩ (-e) := bounds_neg hs
  rw [pair,sub_eq_add_neg]
  exact ⟨normalize_bounds (bounds_add hx ht),normalize_bounds (bounds_add hx hs)⟩

def Columns.padded (c : Columns) : Columns :=
  ⟨fun i j l => extendBy (c.gradient i j l) nodeBuffer,
   fun k l => extendBy (c.seam k l) (seamBuffer k l)⟩

/-- A fixed, unpadded enclosure for all source and receiver motions.
    Only the triangular subdomain is needed for the conclusion. -/
structure RawCover (θ : ℝ) (v w : Fin 14 → ℝ) (c : Columns) : Prop where
  gradient : ∀ i j l, bounds (c.gradient i j l) (rawNodes θ v w i j l*matrixUnit)
  seam : ∀ k l, bounds (c.seam k l) (rawSeamColumn θ w k l*matrixUnit)

theorem RawCover.pad {θ : ℝ} {v w : Fin 14 → ℝ} {c : Columns}
    (h : RawCover θ v w c) : ColumnCover θ v w c.padded := by
  have hn : 0 ≤ errorPad := by norm_num [errorPad]
  refine ⟨fun i j l => extend_pair (h.gradient i j l) (mul_nonneg hn unit_positive.le) node_pad,?_⟩
  intro k l
  have hs : 0 ≤ seamPad k l := by
    have hp := lam_pos k
    unfold seamPad
    split_ifs <;> positivity
  exact extend_pair (h.seam k l) (mul_nonneg hs unit_positive.le) (seam_pad k l)

theorem tests_of_fixed_columns {θ : ℝ} {v : Fin 14 → ℝ} {c : Columns}
    (hv : ∀ j, |v j| ≤ 0.002)
    (hr : ∀ v w : Fin 14 → ℝ, (∀ j, |v j| ≤ 0.002) → (∀ j, |w j| ≤ 0.002) →
      RawCover θ v w c) (hb : TriangularChecks c.padded.book) : ColumnTests θ v := by
  intro x hx a ha
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.1,ha.2.trans hx.2⟩
  exact ⟨c.padded,(hr _ _ (along_small hv hx) (along_small hv ha')).pad,hb⟩

end Wits.Gaussian.V14.Phase.Hessian

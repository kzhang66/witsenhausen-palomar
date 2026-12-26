/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP84WideSmooth_T

@[expose] public section

/-! ### E18Mesh -/
section
/-! The trapezoid sum with step 1/135 on |y| ≤ 60 for the row integrals of an arbitrary finite cloud.
The strip estimate `strip_band` and the Fourier estimate `trapezoid` are existing theorems; only the wrapper is new. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
open Flow Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
variable {ι : Type} [Fintype ι] {m U : ι → ℝ} {u y : ℝ} {q : Bool}

/-- Posterior mean of a finite cloud of masses `m` at the signals `U`. -/
def cloudFit (m U : ι → ℝ) (y : ℝ) : ℝ :=
  (∑ j, m j*gauss (y-U j)*U j)/(∑ j, m j*gauss (y-U j))

theorem cloud_receiver (m U : ι → ℝ) (y : ℝ) : cReceiver m U y = (cloudFit m U y:ℂ) := by
  rw [cReceiver,cMoment,cDensity,cloudFit,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [cWeight,←Complex.ofReal_sub,real_phi,Complex.ofReal_mul,Complex.ofReal_mul]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [cWeight,←Complex.ofReal_sub,real_phi,Complex.ofReal_mul]

theorem cloud_total (h : StripData m U) [Nonempty ι] (y : ℝ) : 0 < ∑ j, m j*gauss (y-U j) :=
  Finset.sum_pos (fun j _ => mul_pos (h.positive j) (bell_positive _)) Finset.univ_nonempty

theorem cloud_range (h : StripData m U) [Nonempty ι] (y : ℝ) : |cloudFit m U y| ≤ 45 := by
  have ht := cloud_total h y
  rw [cloudFit,abs_div,abs_of_pos ht,div_le_iff₀ ht,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hp := mul_pos (h.positive j) (bell_positive (y-U j))
  rw [abs_mul,abs_of_pos hp,mul_comm]
  exact mul_le_mul_of_nonneg_right (h.limits j) hp.le

theorem cloud_row (m U : ι → ℝ) (q : Bool) (u y : ℝ) :
    stripRow q m U u y = (rowPart q (cloudFit m U) u y:ℂ) := by
  rw [stripRow,cloud_receiver,part_cast,integrandC]

theorem cloud_mesh (h : StripData m U) [Nonempty ι] (hu : |u| ≤ 45) (q : Bool) :
    |(∑ k ∈ retained135, rowPart q (cloudFit m U) u (grid135 k))/135 -
      ∫ y, rowPart q (cloudFit m U) u y| < 3.1/10^26 := by
  have hf := cloud_row m U q u
  have hb := strip_band h hu q
  have he := (trapezoid hb (by norm_num : (0:ℝ)<135) (by norm_num : (0:ℝ)<0.084)
    (by norm_num)).trans_lt mesh_135
  have hd : ‖periodicSum (stripRow q m U u) 135 0 -
      (((∑ k ∈ retained135, rowPart q (cloudFit m U) u (grid135 k))/135:ℝ):ℂ)‖ < 1/10^42 := by
    rw [←finite_real135 _ hf]
    refine omitted135 hb (fun k hk => ?_)
    rw [hf,part_cast]
    exact row_decay (outside135 hk) hu (cloud_range h _) q
  simp_rw [hf] at he
  rw [integral_complex_ofReal] at he
  rw [norm_sub_rev] at hd
  rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub]
  rw [←dist_eq_norm] at hd he ⊢
  exact (dist_triangle _ (periodicSum (stripRow q m U u) 135 0) _).trans_lt
    ((add_lt_add hd he).trans_le (by norm_num))

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### E18Stub -/
section
/-! The definitions for E.18 that are not in the closure of CP84WideSmooth, from the
modules named in the comments. -/
open MeasureTheory Set Filter Topology
noncomputable section

namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
open Real Recurrence

-- V14NewGramBernsteinRowIntegral.lean
def testReal (sq : Bool) (receiver : ℝ → ℝ) (x d χ₀ : ℝ) (c e : List ℤ)
    (p : Outer.Polynomial) (z : ℝ) :=
  let G := givenRow true receiver x χ₀ c e p z
  density (cutPos x c) (cutPos x e) z * (if sq then G^2 else 2*G*physicalEll x d z c e p)

-- V14NewGramBernsteinReceiver.lean
structure Family (m : ℕ) where
  phase : ℝ
  rate : ℝ
  shift : ℝ
  cuts : Fin (m+1) → List ℤ
  cells : Fin m → Outer.Polynomial

def arcFamily (x : ℝ) : Family 12 :=
  ⟨x,2/pin,(1+x)*pin/2,Outer.Arc.cuts,Outer.Arc.cells⟩

def wideFamily (x : ℝ) : Family 13 :=
  ⟨x,6.25,0.16*x,Outer.Wide13.cuts,Outer.Wide13.cells⟩

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
open Real Finset V13.FixedPath
variable {m : ℕ} {g₀ : Family (m+1)}

-- V14NewGramBernsteinReceiver.lean
def r (g : Family m) (i : Fin m) (z : ℝ) := Outer.trial (g.cells i) g.phase z - g.shift

def joint (g : Family m) (y : ℝ) (i : Fin m) (z : ℝ) :=
  density (cutPos g.phase (g.cuts i.castSucc)) (cutPos g.phase (g.cuts i.succ)) z *
    V13.Flow.gauss (y-g.r i z)

def total (g : Family m) (y : ℝ) := ∑ i, referenceW (g.joint y i)

def moment (g : Family m) (y : ℝ) := ∑ i, referenceW (fun z => g.joint y i z*g.r i z)

def fit (g : Family m) (y : ℝ) := g.moment y/g.total y

-- V14NewGramBernsteinMaterialGap.lean
def trialTest (g : Family m) (sq : Bool) (h : ℝ → ℝ) (i : Fin m) :=
  testReal sq h g.phase g.rate g.shift (g.cuts i.castSucc) (g.cuts i.succ) (g.cells i)

def exactMaterial (g : Family m) (sq : Bool) (h : ℝ → ℝ) :=
  ∑ i, referenceW (g.trialTest sq h i)

-- V14NewGramBernsteinExtendedRefit.lean
def input (g : Family m) (i : Fin m) (z : ℝ) :=
  blend (cutPos g.phase (g.cuts i.castSucc)) (cutPos g.phase (g.cuts i.succ)) z

def pointG (g : Family m) (h : ℝ → ℝ) (i : Fin m) (z : ℝ) :=
  row0 true h (g.input i z-g.shift) (g.r i z)

-- V14NewGramBernsteinBoundaryGap.lean
def cutCost (g : Family m) (h : ℝ → ℝ) (i : Fin m) (z : ℝ) :=
  row0 false h (g.input i z-g.shift) (g.r i z)

def cutWeight (g₀ : Family (m+1)) (i : Fin m) :=
  Arithmetic.normal (cutPos g₀.phase (g₀.cuts i.castSucc.succ)/5)/5

def cutSpeed (g₀ : Family (m+1)) (i : Fin m) :=
  cutVel g₀.phase g₀.rate (g₀.cuts i.castSucc.succ)

def jump (g₀ : Family (m+1)) (h : ℝ → ℝ) (i : Fin m) :=
  g₀.cutCost h i.castSucc 1-g₀.cutCost h i.succ (-1)

def edgeTerm (g₀ : Family (m+1)) (sq : Bool) (h : ℝ → ℝ) (i : Fin m) :=
  g₀.cutWeight i * (if sq then (g₀.jump h i)^2 else g₀.cutSpeed i*g₀.jump h i)

def boundary (g₀ : Family (m+1)) (sq : Bool) (J : Finset (Fin m)) (h : ℝ → ℝ) :=
  ∑ i ∈ J, g₀.edgeTerm sq h i

-- V14NewGramBernsteinRefitTotals.lean
def continuousForce (g₀ : Family (m+1)) :=
  g₀.exactMaterial false g₀.fit+g₀.boundary false univ g₀.fit

-- V14NewGramBernsteinMeshColumns.lean
def freeCuts (k : Fin m) := univ.filter (fun i => (i : Fin m) ≠ k)

def etaSq (g : Family m) := g.exactMaterial true g.fit

def zetaSq (g₀ : Family (m+1)) (k : Fin m) := g₀.boundary true (freeCuts k) g₀.fit

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family

end
end

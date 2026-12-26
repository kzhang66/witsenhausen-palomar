/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14BridgeStripTraces
public import WitsBenchmark.V14BridgeWideApply_T
public import WitsBenchmark.PracRulePrecision

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}
open Trace Gain
open Outer.Debit
/-- The common value at parameter zero is independent of the stopped signal. -/
def basePrice (θ : ℝ) (c : Fin 14 → ℝ) :=
  Outer.fittedJ (classical.source.restrict (Icc (-49.4) 49.4)) 0.04 (anchorSignal θ c)

def allowance (w : ℝ) := (1e-14:ℝ)^2+2.3*(5e-11)^2*w
def spare (w j u v I : ℝ) :=
  I-j+5.6*Real.sqrt (allowance w)*w+1.5*1e-14*w-(0.020*u^2+0.063*v^2)

theorem eliminate {w j u v I d n : ℝ} (hw : 0 ≤ w) (hn : 0 ≤ n) :
    (∃ A : ℝ, A^2 = allowance w ∧
     ∃ B M g : ℝ, g^2 ≤ M ∧ 0.020*u^2+0.063*v^2 ≤ B-M/(0.04-0.008) ∧
       j+B-5.6*A*w-1.5*1e-14*w ≤ I ∧ -2*(A+g)*n ≤ d) ↔
    0 ≤ spare w j u v I ∧
    -2*(Real.sqrt (allowance w)+Real.sqrt (0.032*spare w j u v I))*n ≤ d := by
  have hq : 0 ≤ allowance w := by unfold allowance;positivity
  constructor
  · rintro ⟨A,ha,B,M,g,hg,hb,hi,hd⟩
    have he : A ≤ Real.sqrt (allowance w) := Real.le_sqrt_of_sq_le ha.le
    have hm : g^2 ≤ 0.032*spare w j u v I := by
      unfold spare
      have hB : M ≤ (B-(0.020*u^2+0.063*v^2))*(0.04-0.008) :=
        (div_le_iff₀ (by norm_num : (0:ℝ)<0.04-0.008)).mp (by linarith only [hb])
      linarith only [hg,hB,hi,mul_le_mul_of_nonneg_right he hw]
    have ht := Real.le_sqrt_of_sq_le hm
    refine ⟨by linarith only [hm,sq_nonneg g],?_⟩
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left (add_le_add he ht)
      (by norm_num : (-2:ℝ) ≤ 0)) hn).trans hd
  rintro ⟨hs,hd⟩
  refine ⟨_,Real.sq_sqrt hq,spare w j u v I+(0.020*u^2+0.063*v^2),
    0.032*spare w j u v I,Real.sqrt (0.032*spare w j u v I),
    (Real.sq_sqrt (by positivity)).le,?_,?_,hd⟩
  · exact le_of_eq (by ring)
  · unfold spare
    exact le_of_eq (by ring)

def surplus (θ : ℝ) (c : Fin 14 → ℝ) :=
  spare (V classical θ c) (rowValue classical θ) (part classical θ c false)
    (part classical θ c true) (basePrice θ c)

def slopeTest (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) (z : ℝ) :=
  -2*(Real.sqrt (allowance (V classical θ c))+Real.sqrt (0.032*surplus θ c)) *
    rowError classical T θ c z ≤
    deriv (Outer.Debit.path classical 49.4 (anchorSignal θ c) (stopped T z)) 0

theorem price_zero (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) (z : ℝ) :
    Outer.Debit.path classical 49.4 (anchorSignal θ c) (stopped T z) 0 = basePrice θ c := by
  rw [Outer.Debit.path,show Outer.along (anchorSignal θ c) (stopped T z) 0 =
    anchorSignal θ c by funext x;simp [Outer.along]]
  rfl

theorem cost_slope_iff (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) (z : ℝ) :
    gramBound classical T θ c z ↔ 0 ≤ surplus θ c ∧ slopeTest T θ c z := by
  unfold surplus slopeTest
  have h := eliminate (w:=V classical θ c) (j:=rowValue classical θ)
    (u:=part classical θ c false) (v:=part classical θ c true)
    (I:=basePrice θ c)
    (d:=deriv (Outer.Debit.path classical 49.4 (anchorSignal θ c) (stopped T z)) 0)
    (n:=rowError classical T θ c z) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine Iff.trans ?_ h
  rw [←price_zero T θ c z]
  exact exists_congr fun _ => and_congr_right fun _ => ⟨Gram.forms,fun h => ⟨h⟩⟩

theorem two_screen_iff (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) :
    (gramBound classical T θ c 47 ∧ gramBound classical T θ c 48.5) ↔
    0 ≤ surplus θ c ∧ slopeTest T θ c 47 ∧ slopeTest T θ c 48.5 := by
  rw [cost_slope_iff,cost_slope_iff]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩
end Wits.Gaussian.V14.Inward.Reach.Joint

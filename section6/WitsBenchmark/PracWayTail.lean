/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracWayGap
public import Wits.BoxRounding

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

theorem tail_145 : 0.073 < noise.real (Iic (-1.45)) := by
  have hn : noise.map (fun x => -x) = noise := Remote.reflect_map _
  have he : noise.real (Iic (-1.45)) = TableBound.Q 1.45 := by
    conv_lhs => rw [← hn]
    rw [Measure.real,Measure.map_apply (by fun_prop) measurableSet_Iic,
      show (fun x : ℝ => -x) ⁻¹' Iic (-1.45) = Ici 1.45 by ext;simp]
    rfl
  rw [he,TableBound.Q_area (by norm_num)]
  have hu := (TableBound.approx_bounds true 3 (x:=1.45) (by norm_num)).2
  have hb : TableBound.unnorm true 1.45 ≤ 1.0701 := by
    exact hu.trans (by norm_num [TableBound.approx,TableBound.element,TableBound.baseTerm,
      Finset.sum_range_succ,Nat.factorial])
  have hv : unitFactor ≤ 0.39895 := by
    have h := TableBound.normal_box.2
    norm_num [TableBound.prec,TableBound.cHigh] at h
    linarith only [h]
  linarith only [mul_le_mul_of_nonneg_left hb norm_pos.le,hv]

theorem trace_noise (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (hr : R h u ≤ 0.24) :
    -4.2/(1+1.30) ≤ h (u + -1.45)-u := by
  by_contra! hh
  let k : ℝ := (4.2/(1+1.30))^2
  let S := Iic (-1.45:ℝ)
  have hi : Integrable (S.indicator (fun _ => k)) noise :=
    (integrable_const k).indicator measurableSet_Iic
  have hu : ∀ z, S.indicator (fun _ => k) z ≤ (u-h (u+z))^2 := by
    intro z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      have hx' : h (u+z) ≤ h (u + -1.45) := hm (add_le_add le_rfl hz)
      exact pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4.2/(1+1.30))
        (by linarith only [hh,hx']) 2
    rw [indicator_of_notMem hz]
    exact sq_nonneg _
  have he := (integral_mono hi (R_integrable hc hb hg u) hu).trans hr
  rw [integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul] at he
  unfold k at he
  linarith only [he,tail_145]

end Wits.Gaussian.Local.Low

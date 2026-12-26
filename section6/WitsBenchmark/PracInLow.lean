/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInGrowth
public import WitsBenchmark.PracWayBarrier

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem tail_172 : 0.04268 < noise.real (Iic (-1.72)) := by
  have hn : noise.map (fun x => -x) = noise := Remote.reflect_map _
  have he : noise.real (Iic (-1.72)) = TableBound.Q 1.72 := by
    conv_lhs => rw [← hn]
    rw [Measure.real,Measure.map_apply (by fun_prop) measurableSet_Iic,
      show (fun x : ℝ => -x) ⁻¹' Iic (-1.72) = Ici 1.72 by ext;simp]
    rfl
  rw [he,TableBound.Q_area (by norm_num)]
  have hu := (TableBound.approx_bounds true 4 (x:=1.72) (by norm_num)).2
  have hb : TableBound.unnorm true 1.72 ≤ 1.1463 := by
    exact hu.trans (by norm_num [TableBound.approx,TableBound.element,TableBound.baseTerm,
      Finset.sum_range_succ,Nat.factorial])
  have hv : unitFactor ≤ 0.39895 := by
    have h := TableBound.normal_box.2
    norm_num [TableBound.prec,TableBound.cHigh] at h
    linarith only [h]
  linarith only [mul_le_mul_of_nonneg_left hb norm_pos.le,hv]


def conditions (V g k : ℝ) :=
  (V=0.24 ∧ g=5 ∧ k=1.10) ∨ (V=0.24 ∧ g=4.2 ∧ k=0.76) ∨ (V=0.27 ∧ g=4.2 ∧ k=0.66)

theorem values (hc : conditions V g k) :
    0 < g ∧ 0 < k ∧ V < 0.04268*(g/(1+k))^2 := by
  rcases hc with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num

theorem starts (hc : Continuous H) (hm : Monotone H) (hb : 0 ≤ B)
    (hg : ∀ y, |H y| ≤ 2*|y|+B) (hr : R H u ≤ V) (ha : conditions V g k) :
    -g/(1+k) ≤ H (u + -1.72)-u := by
  by_contra! hh
  obtain ⟨hp,hq,hv⟩ := values ha
  let m : ℝ := (g/(1+k))^2
  let S := Iic (-1.72:ℝ)
  have hi : Integrable (S.indicator (fun _ => m)) noise :=
    (integrable_const m).indicator measurableSet_Iic
  have hu : ∀ z, S.indicator (fun _ => m) z ≤ (u-H (u+z))^2 := by
    intro z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      have hx' : H (u+z) ≤ H (u + -1.72) := hm (add_le_add le_rfl hz)
      rw [neg_div] at hh
      exact pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ g/(1+k)) (by linarith only [hh,hx']) 2
    rw [indicator_of_notMem hz]
    exact sq_nonneg _
  have he := (integral_mono hi (R_integrable hc hb hg u) hu).trans hr
  rw [integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul] at he
  unfold m at he
  exact (not_le.mpr hv) (le_trans (mul_le_mul_of_nonneg_right tail_172.le (sq_nonneg _)) he)

end Wits.Gaussian.Local.Low.Incoming

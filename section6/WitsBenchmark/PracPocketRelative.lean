/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketPopulation

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}

def tailTest (l r x : ℝ) :=
  (Ioi r).indicator (fun _ => (1:ℝ)) x - 0.405*(Ioo l r).indicator (fun _ => (1:ℝ)) x

theorem test_area (p : Parameters) (l r : ℝ) :
    Integrable (tailTest l r) p.source ∧
    (∫ x, tailTest l r x ∂p.source) = right p r-0.405*share p l r := by
  have h := (integrable_const (μ:=p.source) (1:ℝ)).indicator (measurableSet_Ioi (a:=r))
  have he := ((integrable_const (μ:=p.source) (1:ℝ)).indicator
    (measurableSet_Ioo (a:=l) (b:=r))).const_mul (0.405:ℝ)
  refine ⟨h.sub he,?_⟩
  rw [show tailTest l r = fun x => (Ioi r).indicator (fun _ => (1:ℝ)) x -
    0.405*(Ioo l r).indicator (fun _ => (1:ℝ)) x from rfl,integral_sub h he,
    integral_const_mul,integral_indicator measurableSet_Ioi,integral_indicator measurableSet_Ioo,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one]
  rfl

theorem right_ratio (hp : p.σ=5) (ha : 4 ≤ a) :
    right p (a+2.15) ≤ 0.405*share p (a-2.5) (a+2.15) := by
  have h1 := test_area p (a-2.5) (a+2.15)
  have h2 := test_area p 1.5 6.15
  rw [← sub_nonpos,← h1.2]
  refine signed_shift hp (t:=a-4) (a:=6.15) (sub_nonneg.mpr ha)
    h1.1 h2.1 ?_ ?_ ?_ (by rw [h2.2];exact sub_nonpos.mpr (baseline hp))
  · intro x
    have h : a-4+x ∈ Ioi (a+2.15) ↔ x ∈ Ioi (6.15:ℝ) := by
      simp only [mem_Ioi];constructor <;>intro h <;>linarith only [h]
    have g : a-4+x ∈ Ioo (a-2.5) (a+2.15) ↔ x ∈ Ioo (1.5:ℝ) 6.15 := by
      simp only [mem_Ioo];constructor <;> rintro ⟨hx,hy⟩ <;> constructor <;> linarith only [hx,hy]
    simp only [tailTest,indicator,h,g,le_refl]
  · intro x hx
    rw [tailTest,indicator_of_notMem (show x ∉ Ioi (6.15:ℝ) from not_lt.mpr hx)]
    by_cases h : x ∈ Ioo (1.5:ℝ) 6.15
    · rw [indicator_of_mem h];norm_num
    rw [indicator_of_notMem h];norm_num
  intro x hx
  rw [tailTest,indicator_of_mem (mem_Ioi.mpr hx),
    indicator_of_notMem (show x ∉ Ioo (1.5:ℝ) 6.15 from fun h => not_lt.mpr hx.le h.2)]
  norm_num

theorem exterior (hp : p.σ=5) (ha : 4 ≤ a) (hb : a ≤ 11.4)
    (hl : l ≤ a-2.5) (hr : a+2.15 ≤ r) :
    0.034 < share p l r ∧ p.source.real (Ioi r) ≤ 0.405*share p l r := by
  have hs : share p (a-2.5) (a+2.15) ≤ share p l r := measureReal_mono (Ioo_subset_Ioo hl hr)
  exact ⟨(exterior_floor hp ha hb).trans_le hs,(measureReal_mono (Ioi_subset_Ioi hr)).trans
    ((right_ratio hp ha).trans (mul_le_mul_of_nonneg_left hs (by norm_num)))⟩

theorem exterior_left (hp : p.σ=5) (ha : a ≤ -4) (hb : -11.4 ≤ a)
    (hl : l ≤ a-2.15) (hr : a+2.5 ≤ r) :
    0.034 < share p l r ∧ p.source.real (Iio l) ≤ 0.405*share p l r := by
  have hh := exterior hp (a:=-a) (l:=-r) (r:=-l) (by linarith only [ha]) (by linarith only [hb])
    (by linarith only [hr]) (by linarith only [hl])
  rw [reflect_share] at hh
  rw [reflect_right]
  exact hh

end Wits.Gaussian.Local.Scatter.Narrow

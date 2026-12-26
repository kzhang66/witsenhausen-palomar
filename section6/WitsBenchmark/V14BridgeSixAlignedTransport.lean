/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeSixActionConclusion
public import Wits.FineWeight

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

open Central
variable {Y F : ℝ → ℝ} {D : Bool → Fin 6 → Set ℝ}

theorem ratio (hx : x ∈ mid) (hu : |u| ≤ 1.19e-4) :
    dens classical x ≤ 1.001 * dens classical (x+u) := by
  have hx' : |x| ≤ 49.4 := le_of_not_gt hx
  have hp := mul_le_mul hx' hu (abs_nonneg u) (by norm_num)
  rw [← abs_mul] at hp
  have h2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
  rw [sq_abs] at h2
  have h : -x^2/(2*classical.σ^2) ≤ 0.00024 + -(x+u)^2/(2*classical.σ^2) := by
    rw [show classical.σ = 5 by rfl]
    linarith only [h2,(abs_le.mp hp).2]
  have e : Real.exp 0.00024 ≤ 1.001 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_add] at he
  rw [Wits.Gaussian.V14.density_identity,Wits.Gaussian.V14.density_identity,mul_left_comm (1.001:ℝ)]
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le))
    (by have := classical.hs;positivity)

/-- 'image i' is a destination interval. The inverse translation is
one-to-one on each destination and no two destinations overlap. -/
structure Translations (Y : ℝ → ℝ) (image : Fin 12 → Set ℝ) (step : Fin 12 → ℝ) : Prop where
  meas : ∀ i, MeasurableSet (image i)
  sep : ∀ i j x, x ∈ image i → x ∈ image j → i = j
  small : ∀ i, |step i| ≤ 1.19e-4
  shift : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ mid → x ≠ Y x →
    ∃ i, Y x = x + step i ∧ Y x ∈ image i

variable {image : Fin 12 → Set ℝ} {step : Fin 12 → ℝ}
theorem transfer (H : Translations Y image step)
    (hf : Integrable (fun x => F x ^ 2) classical.source)
    (hg : Integrable (fun x => (mid.indicator (F ∘ Y) x)^2) classical.source) :
    (∫ x, (mid.indicator (F ∘ Y) x)^2 ∂classical.source) ≤
      2.001 * ∫ x, F x ^ 2 ∂classical.source := by
  let f := fun x => dens classical x * F x ^ 2
  let b := fun i => (image i).indicator f
  let c := fun i x => b i (x + step i)
  obtain ⟨hi,he⟩ := Gain.to_density (p := classical) hf
  obtain ⟨hi',he'⟩ := Gain.to_density (p := classical) hg
  have hb (i) : Integrable (b i) := hi.indicator (H.meas i)
  have hc (i) : Integrable (c i) := (hb i).comp_add_right _
  have hf0 (x) : 0 ≤ f x := mul_nonneg (Fine.d_pos ..).le (sq_nonneg _)
  have h0 (i x) : 0 ≤ b i x := indicator_nonneg (fun x _ => hf0 x) _
  have hc0 (i x) : 0 ≤ c i x := h0 i _
  have HS : (∫ x, ∑ i, c i x) ≤ ∫ x, f x := by
    rw [integral_finsetSum _ (fun i _ => hc i)]
    have eq (i) : (∫ x, c i x) = ∫ x, b i x := integral_add_right_eq_self (b i) (step i)
    simp_rw [eq]
    rw [← integral_finsetSum _ (fun i _ => hb i)]
    apply integral_mono (integrable_finsetSum _ fun i _ => hb i) hi
    intro x
    change (∑ i, b i x) ≤ f x
    by_cases h : ∃ i, x ∈ image i
    · obtain ⟨i,h⟩ := h
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
        show b i x = f x from indicator_of_mem h _]
      exact fun j _ hn => indicator_of_notMem (fun hx => hn (H.sep j i x hx h)) _
    rw [Finset.sum_eq_zero (fun i _ => show b i x = 0 from
      indicator_of_notMem (fun hx => h ⟨i,hx⟩) _)]
    exact hf0 _
  rw [← he',← he]
  have hh : Integrable (fun x => ∑ i, c i x) := integrable_finsetSum _ (fun i _ => hc i)
  have hs : Integrable f := hi
  apply le_trans (integral_mono_ae hi' (hs.add (hh.const_mul 1.001)) _) _
  swap
  · change (∫ x, f x+1.001*(∑ i, c i x)) ≤ 2.001*(∫ x, f x)
    rw [integral_add hs (hh.const_mul _),integral_const_mul]
    linarith only [HS]
  filter_upwards [H.shift] with x hx
  change dens classical x * (mid.indicator (F ∘ Y) x)^2 ≤ f x + 1.001*(∑ i, c i x)
  have h0' : 0 ≤ ∑ i, c i x := Finset.sum_nonneg fun i _ => hc0 i x
  by_cases h : x ∈ mid
  · rw [indicator_of_mem h,Function.comp_apply]
    by_cases hn : x = Y x
    · rw [← hn]
      exact le_add_of_nonneg_right (by positivity)
    obtain ⟨i,hy,hm⟩ := hx h hn
    rw [hy] at hm ⊢
    apply le_add_of_nonneg_of_le (hf0 _)
    apply le_trans _ (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun j => c j x) (fun j _ => hc0 j x) (Finset.mem_univ i)) (by norm_num : (0:ℝ) ≤ 1.001))
    change _ ≤ 1.001 * b i (x+step i)
    rw [show b i (x+step i) = f (x+step i) from indicator_of_mem hm _]
    unfold f
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ratio h (H.small i)) (sq_nonneg _)
  rw [indicator_of_notMem h];simp only [zero_pow (by decide : 2 ≠ 0),mul_zero]
  exact add_nonneg (hf0 _) (by positivity)

theorem rms_triangle {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {a b : ℝ} (hf : Bound μ f a) (hg : Bound μ g b)
    (ha : 0 < a) (hb : 0 ≤ b) :
    rms μ (fun x => f x + g x) ≤ a+b := by
  by_contra! h
  let e := (rms μ (fun x => f x + g x)-(a+b))/2
  have he : 0 < e := half_pos (sub_pos.mpr h)
  have h1 := hf.add (hg.weaken hb (le_add_of_nonneg_right he.le)) ha (by positivity)
  have h2 := h1.rms_le (by positivity)
  unfold e at h2
  linarith

end Wits.Gaussian.V14.ClassicalBounds

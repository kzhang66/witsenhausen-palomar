/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHarm
public import WitsBenchmark.V14SavingCone_M
public import WitsBenchmark.V14SavingFirstGrid

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

theorem binary_grid (hc : Continuous h) (hb : 0 ≤ k) (hg : ∀ y, |h y| ≤ 2*|y|+k)
    (hn : 0 < n) (ha : 0 ≤ a) (he : a ≤ e) (he' : e ≤ b) (hv : R h u ≤ V) :
    (a^2*shortSum b n-V)/n ≤ R h (u+e) := by
  refine le_trans (div_le_div_of_nonneg_right (sub_le_sub ?_ hv) hn.le)
    (binary_future hc hb hg u e hn)
  have hl := (short_lower hn b).2.trans (overlap_decreases hn (ha.trans he) he')
  exact mul_le_mul (pow_le_pow_left₀ ha he 2) hl (short_lower hn b).1 (sq_nonneg _)

def step (i : ℕ) : ℝ := (i:ℝ)/100

theorem price_index (he : 0 ≤ e) (h : e < 8) :
    ∃ i < 800, step i ≤ e ∧ e ≤ step (i+1) := by
  have hn : 0 ≤ 100*e := by positivity
  refine ⟨⌊100*e⌋₊,(Nat.floor_lt hn).mpr (by norm_num;linarith),?_⟩
  unfold step
  push_cast
  constructor
  · linarith only [Nat.floor_le hn]
  · linarith only [Nat.lt_floor_add_one (100*e)]

theorem knot_bound (ht : ∀ x, Wits.Opt 0.04 f x (T x)) (hu : Wits.Opt 0.04 f r u)
    (hf : ∀ x, 0 ≤ f x) (hd : d ≤ u-r) (hv : f u ≤ V) (hs : 0 ≤ s)
    (L : ℕ → ℝ)
    (hL : ∀ i < 800, ∀ e ∈ Icc (step i) (step (i+1)), L i ≤ C f r u e)
    (hgrid : ∀ i < 800, 0.08*s*step (i+1)-L i ≤ w)
    (hfar : far V d s ≤ w) : A f T r u s ≤ w := by
  obtain ⟨e,he,hh⟩ := realization ht hu hs
  rw [hh]
  rcases lt_or_ge e 8 with h|h
  · obtain ⟨i,hi,h₁,h₂⟩ := price_index he h
    exact (cell_objective hs h₂ (hL i hi e ⟨h₁,h₂⟩)).trans (hgrid i hi)
  exact (far_grid hf h hd hv).trans hfar

def knot (i : ℕ) : ℝ := (i:ℝ)/20

def chord (a b x y s : ℝ) := (b-s)/(b-a)*x+(s-a)/(b-a)*y

theorem interpolation (hc : ConvexOn ℝ (Ici 0) f)
    (ha : 0 ≤ a) (hab : a < b) (hs : s ∈ Icc a b) (hx : f a ≤ x) (hy : f b ≤ y) :
    f s ≤ chord a b x y s := by
  have hp := sub_pos.mpr hab
  have h₁ := div_nonneg (sub_nonneg.mpr hs.2) hp.le
  have h₂ := div_nonneg (sub_nonneg.mpr hs.1) hp.le
  have h₃ : (b-s)/(b-a)+(s-a)/(b-a) = 1 := by field_simp; ring
  have h₄ := hc.2 (show a ∈ Ici (0:ℝ) from ha)
    (show b ∈ Ici (0:ℝ) from ha.trans hab.le) h₁ h₂ h₃
  simp only [smul_eq_mul] at h₄
  rw [show (b-s)/(b-a)*a+(s-a)/(b-a)*b = s by field_simp; ring] at h₄
  exact h₄.trans (add_le_add (mul_le_mul_of_nonneg_left hx h₁) (mul_le_mul_of_nonneg_left hy h₂))

end Wits.Gaussian.V14.Saving

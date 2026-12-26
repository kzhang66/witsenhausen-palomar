/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInBudget
public import WitsBenchmark.PracInRange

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

variable {n₀ i₀ j₀ a₁ : ℤ}
theorem next_coord (i : ℤ) : coord (i+1)=coord i + 0.025 := by
  unfold coord;push_cast;ring

theorem patch_here (hz : z ∈ Ioo (coord i₀) (coord i₀+0.025)) :
    patch i₀=true ↔ z ∈ Ioo (-5:ℝ) 0 := by
  have hl := hz.1
  have hr := hz.2
  simp only [patch,decide_eq_true_eq,mem_Ioo]
  constructor
  · rintro ⟨ha,hb⟩
    have h1 := coord_mono ha
    have h2 := coord_mono (show i₀+1 ≤ 0 by omega)
    rw [next_coord] at h2
    norm_num [coord] at h1 h2 hl hr
    constructor <;> linarith only [h1,h2,hl,hr]
  rintro ⟨h1,h2⟩
  constructor
  · by_contra! hx
    have h3 := coord_mono (show i₀+1 ≤ -200 by omega)
    rw [next_coord,show coord (-200) = -5 by norm_num [coord]] at h3
    linarith only [hr,h3,h1]
  by_contra! hx
  have h3 := coord_mono hx
  rw [show coord 0 = 0 by norm_num [coord]] at h3
  linarith only [hl,h3,h2]

theorem patch_allowed (k u v : ℝ) (hz : z ∈ shortInterval (coord i₀)) :
    allowed (cutK i₀ v k) (cutK i₀ v u) z := by
  by_cases h : patch i₀ = true
  · simp only [patch,decide_eq_true_eq] at h
    have h1 := coord_mono h.1
    have h2 := coord_mono (show i₀+1 ≤ 0 by omega)
    rw [next_coord,show coord 0 = 0 by norm_num [coord]] at h2
    rw [show coord (-200) = -5 by norm_num [coord]] at h1
    exact Or.inl ⟨h1.trans hz.1,hz.2.trans h2⟩
  exact Or.inr (by simp [cutK,h])

theorem grid_rectangle {j : ℕ} (hi : -280 ≤ i₀) (hi' : i₀ < 280) (hj : j < 24) :
    rectangle (coord (j:ℤ)) (coord i₀) := by
  have h0 : 0 ≤ coord (j:ℤ) := by unfold coord;positivity
  have h1 : coord (j:ℤ)+0.025 ≤ 0.6 := by
    have hh := coord_mono (show (j:ℤ) ≤ 23 by omega)
    rw [show coord 23 = 0.575 by norm_num [coord]] at hh
    linarith only [hh]
  have h2 : -7 ≤ coord i₀ := by
    exact (show (-7:ℝ) = coord (-280) by norm_num [coord]).le.trans (coord_mono hi)
  have h3 : coord i₀+0.025 ≤ 7 := by
    rw [← next_coord]
    exact (coord_mono (show i₀+1 ≤ 280 by omega)).trans (by norm_num [coord])
  constructor
  · intro y hy
    rw [abs_of_nonneg (h0.trans hy.1)]
    exact hy.2.trans h1
  intro y hy x hx
  have h4 : 0 ≤ y ∧ y ≤ 0.6 := by
    rcases hy with rfl|rfl <;> constructor <;> linarith only [h0,h1]
  have h5 : -7 ≤ x ∧ x ≤ 7 := by
    rcases hx with rfl|rfl <;> constructor <;> linarith only [h2,h3]
  unfold vertexCondition
  simp only [abs_le]
  exact ⟨⟨by linarith only [h4.1],h4.2⟩,⟨by linarith only [h5.1],by linarith only [h5.2]⟩,
    ⟨by linarith only [h4.2,h5.1],by linarith only [h4.1,h5.2]⟩⟩

def lineMoney (b : Region) (c : Tune) (i j h w : ℤ) (z : ℝ) :=
  blend (portion (coord i) z) (money (knotCost b c i j i h w))
    (money (knotCost b c i j (i+1) h w))

theorem at_line (b : Region) (c : Tune) (h w : ℤ)
    (hr : ∀ y, edge (coord i₀) y → vertexCondition (coord j₀) y)
    (hz : z ∈ shortInterval (coord i₀)) (hv : v ∈ Icc (-Rise.read w) (Rise.read h)) :
    lineMoney b c i₀ j₀ h w z ≤ line (coord i₀) z (cutK i₀ v (size c.k))
      (cutK i₀ v (size c.u)) (size c.eta) (size b.jump) v (coord j₀) := by
  have hh (j : ℤ) (hj : edge (coord i₀) (coord j)) :=
    projected b c i₀ j₀ j h w (hr _ hj).2.1 (by rw [coord_sub];exact (hr _ hj).2.2) hv
  have h' := hh (i₀+1) (Or.inr (next_coord _))
  rw [next_coord] at h'
  exact blend_le (part_unit hz) (hh _ (Or.inl rfl)) h'

end Wits.Gaussian.Local.Low.Incoming

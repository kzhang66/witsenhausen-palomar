/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterCone

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving Saving.Near
variable {c ρ : ℝ}

theorem cone_cost (c s : ℝ) :
    cone c s = 0.04 * leftPiece (5*sqrt c) s := by
  unfold leftPiece cone
  rw [max_comm 0,show sqrt c-0.2*s=0.2*(5*sqrt c-s) by ring,
    ← mul_zero (0.2:ℝ),←mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 0.2),mul_pow]
  norm_num

theorem cone_cost_mean (hp : p.σ=5) (r c : ℝ) :
    coneMean p r c = 0.04 * leftEffort p r (5*sqrt c) := by
  unfold coneMean
  simp_rw [cone_cost]
  rw [integral_const_mul,trial_left hp _ (by positivity)]

theorem floor_cost (hp : p.σ=5) (hl : l ≤ r) (hd : 0 ≤ d) (hc : 0.04*d^2 ≤ c) :
    0.04 * leftEffort p l d ≤ coneMean p r c := by
  have h1 : 0.2*d ≤ sqrt c := Real.le_sqrt_of_sq_le (by linarith)
  have h2 : d ≤ 5*sqrt c := by linarith only [h1]
  rw [cone_cost_mean hp,←trial_left hp l hd,←trial_left hp r (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (left_order hp hl d).trans
  apply cond_le (left_integrable _ _ _) (left_integrable _ _ _)
  intro x
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_right h2 _) le_rfl) _

def centerLo (i : ℕ) := 10+(i:ℝ)/4
def centerHi (i : ℕ) := centerLo i+0.25

theorem center_grid (ha : 10 ≤ a) (hu : a ≤ 41) :
    ∃ i : ℕ, i < 124 ∧ a ∈ Icc (centerLo i) (centerHi i) ∧ (i < 60 ↔ a < 25) := by
  let k := ⌊4*(a-10)⌋₊
  have hl : (k:ℝ) ≤ 4*(a-10) := Nat.floor_le (by linarith)
  have hh : 4*(a-10) < (k:ℝ)+1 := Nat.lt_floor_add_one _
  rcases lt_or_ge k 124 with h|h
  · refine ⟨k,h,?_,?_⟩
    · unfold centerHi centerLo
      constructor <;> linarith
    constructor
    · intro hk
      have h' : (k:ℝ) ≤ 59 := by exact_mod_cast (show k ≤ 59 by omega)
      linarith
    intro hk
    exact_mod_cast (show (k:ℝ) < 60 by linarith)
  have h' : 124 ≤ (k:ℝ) := by exact_mod_cast h
  refine ⟨123,by decide,?_,?_⟩
  · norm_num [centerHi,centerLo]
    constructor <;> linarith
  norm_num
  linarith

theorem end_values {i : ℕ} (hi : i < 124) :
    centerHi i ∈ Icc (10:ℝ) 41 := by
  have h : (i:ℝ) ≤ 123 := by exact_mod_cast (show i ≤ 123 by omega)
  have h' : 0 ≤ (i:ℝ) := by positivity
  unfold centerHi centerLo
  constructor <;> linarith

def Regime (i : ℕ) (q d : ℝ) :=
  if i < 60 then (q=4.55 ∧ d=4.64349) ∨ (q=4.95 ∧ d=4.85818) ∨ (q=5.45 ∧ d=4.87462)
  else (q=5.75 ∧ d=5.14295)

theorem goal_cover {i : ℕ} (h : i<60 ↔ a<25) (ρ : ℝ) :
    ∃ d, Regime i (goal a ρ) d ∧ 0 ≤ d ∧
      0.04*d^2 ≤ baseRisk a ρ + 0.032*(goal a ρ)^2 := by
  unfold goal baseRisk Regime
  simp only [h]
  by_cases h₁ : 25 ≤ a
  · simp only [if_pos h₁,if_neg (not_lt.mpr h₁)]
    exact ⟨5.14295,⟨trivial,rfl⟩,by norm_num,by norm_num⟩
  simp only [if_neg h₁,if_pos (lt_of_not_ge h₁)]
  split_ifs
  · exact ⟨4.64349,Or.inl ⟨rfl,rfl⟩,by norm_num,by norm_num⟩
  · exact ⟨4.85818,Or.inr (Or.inl ⟨rfl,rfl⟩),by norm_num,by norm_num⟩
  exact ⟨4.87462,Or.inr (Or.inr ⟨rfl,rfl⟩),by norm_num,by norm_num⟩


end Wits.Gaussian.V14.Geo.OuterTrial

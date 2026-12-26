/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInRear
public import WitsBenchmark.PracInWalls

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

variable {B₀ : Region} {i₁ : ℤ} {A : List ℤ}

theorem coord_mono {i j : ℤ} (hi : i ≤ j) : coord i ≤ coord j :=
  div_le_div_of_nonneg_right (by exact_mod_cast hi) (by norm_num)

theorem rear_limit (hb : spacing B₀)
    (hg : |v| ≤ 2*|z|+18)
    (hl : -1.72 ≤ z → -size B₀.jump/(1+size B₀.q*exp (size B₀.jump*(z+1.72))) ≤ v)
    (hz : z ∈ Icc (coord i₁) (coord (i₁+1))) :
    -Rise.read (rear B₀ i₁) ≤ v := by
  rw [rear]
  split
  next h =>
    have hh : z ≤ 0 := hz.2.trans ((coord_mono (show i₁+1 ≤ 0 by omega)).trans (by norm_num [coord]))
    rw [abs_of_nonpos hh] at hg
    have hh' := hz.1
    unfold Rise.read
    unfold coord at hh'
    push_cast
    linarith only [neg_le_abs v,hg,hh']
  next h =>
    have hn : -1.72 ≤ z :=
      le_trans (le_trans (by norm_num [coord] : (-1.72:ℝ) ≤ coord (-68)) (coord_mono (le_of_not_gt h))) hz.1
    have hw := rear_rational hb (le_of_not_gt h)
    dsimp only at hw
    rw [rear_cast] at hw
    have hp : 0 < size B₀.jump := by unfold size;have := hb.1;positivity
    have hq : 0 < size B₀.q := by unfold size;have := hb.2;positivity
    have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (add_le_add (le_trans (min_le_left _ (0:ℝ)) hz.1) (le_refl (1.72:ℝ))) hp.le)
    have h2 := div_le_div_of_nonneg_left hp.le (by positivity)
      (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left h1 hq.le))
    exact le_trans (neg_le_neg (h2.trans hw)) (by rw [← neg_div];exact hl hn)

def ceiling (A : List ℤ) (H : ℝ → ℝ) :=
  ∀ i : ℕ, i < 129 → ∀ z : ℝ, z ≤ (i:ℝ)/40 → H z ≤ Rise.read (A[i]?.getD 0)

theorem lead_limit (hg : |H z| ≤ 2*|z|+18) (hc : ceiling A H)
    (hz : z ∈ Icc (coord i₁) (coord (i₁+1))) :
    H z ≤ Rise.read (lead A i₁) := by
  rw [lead]
  split
  next h =>
    apply hc _ (by omega)
    apply le_trans hz.2
    unfold coord
    exact div_le_div_of_nonneg_right (by exact_mod_cast Int.self_le_toNat _) (by norm_num)
  next h =>
    have hh : 0 ≤ z :=
      le_trans (le_trans (by norm_num [coord] : (0:ℝ) ≤ coord 128) (coord_mono (le_of_not_gt h))) hz.1
    rw [abs_of_nonneg hh] at hg
    have hh' := hz.2
    unfold Rise.read
    unfold coord at hh'
    push_cast at hh' ⊢
    linarith only [le_abs_self (H z),hg,hh']

theorem use_heights (A : List Rise.Attempt) (hh : Rise.heights (p.fit T) (T r) A) :
    ceiling (A.map Rise.Attempt.c) (localH p T r) := by
  intro i hi z hz
  have he := hh i hi z hz
  simp only [Rise.field,Rise.entry,List.getElem?_map] at he ⊢
  cases h : A[i]? <;> rw [h] at he <;> exact he

end Wits.Gaussian.Local.Low.Incoming

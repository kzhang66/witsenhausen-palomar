/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBridge_M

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

variable {b t : ℝ}

theorem full_coarse (hf : Forced (R h)) (ha : Center (R h) a)
    (hu : u ∈ basin (R h) a) (ht : t ≤ R h a) (x : ℝ) :
    t+0.04*(0.35-t)/(0.35-t+0.04*0.972^2)*(x-a)^2 ≤ row 0.04 (R h) x u := by
  have hh := hf.increase ha hu
  rw [div_pow,sq_abs] at hh
  have hd := (hf.radius ha hu).trans reach_bounds.2
  have h1 : (u-a)^2 ≤ 0.972^2 := by
    rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hd.le 2
  have h2 : t+(0.35-t)*((u-a)^2/0.972^2) ≤ R h u := by
    norm_num at hh ⊢
    linarith only [hh,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h1)]
  have hp : 0 < 0.35-t+0.04*0.972^2 := by linarith [ha.1]
  unfold row
  refine le_trans ?_ (add_le_add (le_refl (0.04*(u-x)^2)) h2)
  rw [← mul_div_right_comm,← le_sub_iff_add_le',div_le_iff₀ hp]
  norm_num
  linarith only [sq_nonneg ((0.35-t)*(u-a)+0.04*0.972^2*(u-x))]

theorem coarse_D (hf : Forced (R h)) (ha : Center (R h) a)
    (hu : u ∈ basin (R h) a) (ht : 0.16 ≤ R h a) (x : ℝ) :
    0.16+0.033*(x-a)^2 ≤ row 0.04 (R h) x u := by
  exact le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (by norm_num)
    (sq_nonneg _))) (full_coarse hf ha hu ht x)

theorem Forced.owner (hf : Forced f) (hu : f u < 0.35) :
    ∃ a, Center f a ∧ u ∈ basin f a := by
  obtain ⟨a,h1,h2⟩ := hf.local_min hu
  refine ⟨a,h2,?_⟩
  unfold basin
  rw [← connectedComponentIn_eq h1]
  exact mem_connectedComponentIn hu

theorem Forced.minimal (hf : Forced f) (ha : Center f a) (hu : u ∈ basin f a) : f a ≤ f u :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha.1.le)
    (sq_nonneg _))) (hf.increase ha hu)

theorem wins_every (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (ho : Opt 0.04 (R h) a u) :
    u = a := by
  have hf := forced hc hm hb hg
  have hh := ho a
  unfold row at hh
  have hu : R h u < 0.35 := by linarith only [hh,ha.1,sq_nonneg (u-a)]
  obtain ⟨c,hc',hv⟩ := hf.owner hu
  have ht := hf.minimal hc' hv
  by_cases he : c = a
  · subst c
    by_contra hn
    linarith only [ht,hh,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  have hs := separation hc hm hb hg hc' ha (Ne.symm he)
  have hx := abs_sub_le a u c
  rw [abs_sub_comm a u] at hx
  have hd := (hf.radius hc' hv).trans reach_bounds.2
  rcases lt_or_ge (R h c) 0.16 with h1|h1
  · have h2 : 3.028 < |u-a| := by linarith only [hx,hd,hs.2.1 h1]
    have h3 := pow_le_pow_left₀ (by norm_num) h2.le 2
    rw [sq_abs] at h3
    linarith only [hh,h3,R_nn h u,ha.1]
  have h2 : 2.578 < |u-a| := by linarith only [hx,hd,hs.1]
  have h3 := pow_le_pow_left₀ (by norm_num) h2.le 2
  rw [sq_abs] at h3
  linarith only [hh,h3,ht,h1,ha.1]

end Wits.Gaussian.Local.Low

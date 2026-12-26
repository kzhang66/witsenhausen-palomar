/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoTrigPrice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
variable {A L U K J H c : ℕ}

theorem freq_recip : 100000000 ≤ 61847000*freq := by
  have hf := freq_sq
  nlinarith only [freq_pos,hf]

theorem sine_control (hl : j ≤ n) (hu : n ≤ J) (hJ : J < 194) :
    let l := (n:ℝ)/100
    let u := ((n:ℝ)+1)/100
    let W := (sineCost j J:ℝ)*freq
    (0 ≤ min (sin (freq*l)) (sin (freq*u)) ∧ min (sin (freq*l)) (sin (freq*u))*100000000 ≤ W) ∧
      0 ≤ sineMax l u ∧ sineMax l u*100000000 ≤ W := by
  have h1 : (j:ℝ) ≤ n := by exact_mod_cast hl
  have h2 : (n:ℝ) ≤ J := by exact_mod_cast hu
  have h3 : (J:ℝ)+1 ≤ 194 := by exact_mod_cast (by omega : J+1 ≤ 194)
  have hu' : ((J:ℝ)+1)/100 ≤ 1.94 := by linarith only [h3]
  have nn {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1.94) : 0 ≤ sin (freq*x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg freq_pos.le hx.1)
      (by linarith only [mul_le_mul_of_nonneg_left hx.2 freq_pos.le,freq_limits.2,Real.pi_gt_d20])
  have hh {x : ℝ} (hx : x ∈ Icc ((j:ℝ)/100) (((J:ℝ)+1)/100)) :
      sin (freq*x)*100000000 ≤ (sineCost j J:ℝ)*freq := by
    have he := (distance_angles (by positivity) hu' hx).2.2
    unfold sineMax at he
    unfold sineCost
    split
    · rename_i h
      have hb : (J:ℝ)+1 ≤ 97 := by exact_mod_cast (by omega : J+1 ≤ 97)
      rw [if_pos (by linarith only [hb])] at he
      have hr := (trig_box (by omega : J+1 ≤ 194)).2.2
      rw [Nat.cast_add,Nat.cast_one,div_mul_eq_mul_div,div_le_iff₀ freq_pos] at hr
      linarith only [hr,he]
    rename_i h
    split
    · rename_i h'
      have hb : 98 ≤ (j:ℝ) := by exact_mod_cast h'
      rw [if_neg (by linarith only [hb,h1,h2]),if_pos (by linarith only [hb])] at he
      have hr := (trig_box (by omega : j ≤ 194)).2.2
      rw [div_mul_eq_mul_div,div_le_iff₀ freq_pos] at hr
      linarith only [hr,he]
    rw [Nat.cast_ofNat]
    linarith only [freq_recip,Real.sin_le_one (freq*x)]
  have hl' : (n:ℝ)/100 ∈ Icc ((j:ℝ)/100) (((J:ℝ)+1)/100) :=
    ⟨by linarith only [h1],by linarith only [h2]⟩
  have ht' : ((n:ℝ)+1)/100 ∈ Icc ((j:ℝ)/100) (((J:ℝ)+1)/100) :=
    ⟨by linarith only [h1],by linarith only [h2]⟩
  have h4 := nn (x:=(n:ℝ)/100) ⟨by positivity,hl'.2.trans hu'⟩
  have h5 := nn (x:=((n:ℝ)+1)/100) ⟨by positivity,ht'.2.trans hu'⟩
  refine ⟨⟨le_min h4 h5,le_trans (mul_le_mul_of_nonneg_right (min_le_left ..)
    (by norm_num)) (hh hl')⟩,?_⟩
  dsimp only [sineMax]
  split
  · exact ⟨h5,hh ht'⟩
  split
  · exact ⟨h4,hh hl'⟩
  rename_i h h'
  have ha : ¬ J < 97 := by
    intro hc
    have : (J:ℝ)+1 ≤ 97 := by exact_mod_cast (by omega : J+1 ≤ 97)
    linarith only [this,h2,h]
  have hb : ¬ 98 ≤ j := by
    intro hc
    have : 98 ≤ (j:ℝ) := by exact_mod_cast hc
    linarith only [this,h1,h']
  rw [sineCost,if_neg ha,if_neg hb,Nat.cast_ofNat,one_mul]
  exact ⟨zero_le_one,freq_recip⟩

end Wits.Gaussian.V14.Geo

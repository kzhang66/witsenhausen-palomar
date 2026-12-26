/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracAlign

@[expose] public section

/-! ### PracCellBox -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem cap_distance {a b j k : ℕ} (ha : (a:ℝ)/mesh ≤ d) (hb : d ≤ (b:ℝ)/mesh)
    (hj : (j:ℝ)/mesh ≤ z) (hk : z ≤ (k:ℝ)/mesh) :
    ((((2*j-b)+(a-2*k)):ℕ):ℝ)/twice ≤ |z-d/2| ∧
    |z-d/2| ≤ ((max (2*k-a) (b-2*j):ℕ):ℝ)/twice := by
  norm_num [mesh] at ha hb hj hk
  rw [Nat.cast_add,diff_cast,diff_cast,Nat.cast_max,diff_cast,diff_cast]
  norm_num [mesh,twice]
  constructor
  · rcases le_total (b:ℝ) (2*j) with h|h
    · rw [max_eq_left (by linarith),max_eq_right (by linarith)]
      linarith [le_abs_self (z-d/2)]
    rw [max_eq_right (by linarith)]
    rcases le_total (a:ℝ) (2*k) with e|e
    · rw [max_eq_right (by linarith)]
      linarith [abs_nonneg (z-d/2)]
    rw [max_eq_left (by linarith)]
    linarith [neg_le_abs (z-d/2)]
  rw [abs_le]
  constructor
  · linarith [le_max_right (max (2*(k:ℝ)-a) 0) (max ((b:ℝ)-2*j) 0),
      le_max_left ((b:ℝ)-2*j) 0]
  linarith [le_max_left (max (2*(k:ℝ)-a) 0) (max ((b:ℝ)-2*j) 0),
    le_max_left (2*(k:ℝ)-a) 0]

theorem face_exp {a b j k : ℕ} (ha : (a:ℝ)/mesh ≤ d) (hb : d ≤ (b:ℝ)/mesh)
    (hb' : b ≤ 115200) (hj : (j:ℝ)/mesh ≤ z) (hk : z ≤ (k:ℝ)/mesh) (hk' : k ≤ 720000) :
    (second (2*a*j) (b*b):ℝ)/scale ≤ G (d*(z-d/2)) ∧
    F (d*(z-d/2)) ≤ (first (2*b*k) (a*a):ℝ)/scale := by
  have hd := le_trans (div_nonneg (Nat.cast_nonneg a) mesh_pos.le) ha
  have h0 := le_trans (div_nonneg (Nat.cast_nonneg j) mesh_pos.le) hj
  have h1 := mul_le_mul ha hj (div_nonneg (Nat.cast_nonneg j) mesh_pos.le) hd
  have h2 := mul_le_mul hb hk h0 (div_nonneg (Nat.cast_nonneg b) mesh_pos.le)
  have h3 := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg a) mesh_pos.le) ha 2
  have h4 := pow_le_pow_left₀ hd hb 2
  norm_num [mesh,div_pow] at h1 h2 h3 h4
  constructor
  · apply second_valid
    norm_num [base,mesh]
    linarith only [h1,h4]
  apply first_valid
  · have hu : (b:ℝ)*k ≤ 115200*720000 := by exact_mod_cast Nat.mul_le_mul hb' hk'
    norm_num [arg,base,mesh]
    linarith only [hu,sq_nonneg (a:ℝ)]
  norm_num [base,mesh]
  linarith only [h2,h3]

end Wits.Gaussian.Local.Low.GridBound
end
end

/-! ### PracReverseBox -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem away_exp {a b j k : ℕ} (ha : (a:ℝ)/mesh ≤ d) (hb : d ≤ (b:ℝ)/mesh)
    (hj : (j:ℝ)/mesh ≤ z) (hk : z ≤ (k:ℝ)/mesh) :
    (second 0 (2*b*k+b*b):ℝ)/scale ≤ G (d*(-z-d/2)) ∧
    F (d*(-z-d/2)) ≤ (first 0 (2*a*j+a*a):ℝ)/scale := by
  have hd := le_trans (div_nonneg (Nat.cast_nonneg a) mesh_pos.le) ha
  have h0 := le_trans (div_nonneg (Nat.cast_nonneg j) mesh_pos.le) hj
  have h1 := mul_le_mul ha hj (div_nonneg (Nat.cast_nonneg j) mesh_pos.le) hd
  have h2 := mul_le_mul hb hk h0 (div_nonneg (Nat.cast_nonneg b) mesh_pos.le)
  have h3 := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg a) mesh_pos.le) ha 2
  have h4 := pow_le_pow_left₀ hd hb 2
  norm_num [mesh,div_pow] at h1 h2 h3 h4
  constructor
  · apply second_valid
    norm_num [base,mesh]
    linarith only [h2,h3,h4]
  apply first_valid
  · rw [Nat.cast_zero]
    exact (sub_nonpos.mpr (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  norm_num [base,mesh]
  linarith only [h1,h3]

theorem away_distance {a b j k : ℕ} (ha : (a:ℝ)/mesh ≤ d) (hb : d ≤ (b:ℝ)/mesh)
    (hj : (j:ℝ)/mesh ≤ z) (hk : z ≤ (k:ℝ)/mesh) :
    ((2*j+a:ℕ):ℝ)/twice ≤ |-z-d/2| ∧ |-z-d/2| ≤ ((2*k+b:ℕ):ℝ)/twice := by
  have hd := le_trans (div_nonneg (Nat.cast_nonneg a) mesh_pos.le) ha
  have h0 := le_trans (div_nonneg (Nat.cast_nonneg j) mesh_pos.le) hj
  rw [abs_of_nonpos (by linarith : -z-d/2 ≤ 0)]
  norm_num [mesh,twice] at ha hb hj hk ⊢
  constructor <;> linarith

end Wits.Gaussian.Local.Low.GridBound
end
end

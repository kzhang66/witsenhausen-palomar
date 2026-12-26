/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBill_M
public import WitsBenchmark.PracHeight

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem aligned {i h n : ℕ} (hh : h ∣ n) (hz : (i:ℝ)*h/mesh ≤ |z|)
    (hz' : |z| < ((i:ℝ)+1)*h/mesh) :
    |z| < (n:ℝ)/mesh ↔ i*h < n := by
  constructor
  · intro hu
    have ht := (div_lt_div_iff_of_pos_right mesh_pos).mp (hz.trans_lt hu)
    exact_mod_cast ht
  intro hn
  apply hz'.trans_le
  rw [div_le_div_iff_of_pos_right mesh_pos]
  obtain ⟨k,rfl⟩ := hh
  have hv : i < k := lt_of_mul_lt_mul_right (hn.trans_eq (mul_comm _ _)) (Nat.zero_le _)
  exact_mod_cast ((Nat.mul_le_mul_right h hv).trans_eq (mul_comm k h))

theorem segment_w {i h : ℕ} (hh : h ∣ 6000)
    (hz : ((i*h:ℕ):ℝ)/mesh ≤ |z|) (hz' : |z| < (((i+1)*h:ℕ):ℝ)/mesh) :
    ladder z = (stepW (i*h):ℝ)/100 ∧ stepW (i*h) ≤ 100 := by
  push_cast at hz hz'
  have h1 := aligned (hh.trans (by decide : 6000 ∣ 240000)) hz hz'
  have h2 := aligned (hh.trans (by decide : 6000 ∣ 270000)) hz hz'
  have h3 := aligned (hh.trans (by decide : 6000 ∣ 288000)) hz hz'
  have h4 := aligned (hh.trans (by decide : 6000 ∣ 312000)) hz hz'
  have h5 := aligned (hh.trans (by decide : 6000 ∣ 336000)) hz hz'
  norm_num [mesh] at h1 h2 h3 h4 h5
  unfold ladder stepW
  norm_num
  simp only [h1,h2,h3,h4,h5]
  split_ifs <;> norm_num

theorem diff_cast (m n : ℕ) : ((m-n:ℕ):ℝ)=max ((m:ℝ)-n) 0 := by
  rcases le_total n m with h|h
  · rw [max_eq_left (sub_nonneg.mpr (by exact_mod_cast h)),Nat.cast_sub h]
  rw [max_eq_right (sub_nonpos.mpr (by exact_mod_cast h)),Nat.sub_eq_zero_of_le h,Nat.cast_zero]

end Wits.Gaussian.Local.Low.GridBound

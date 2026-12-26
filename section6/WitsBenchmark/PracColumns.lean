/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracColumn

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem columns {a b q h n : ℕ} (hd : 0 < d)
    (ha : (a:ℝ)/mesh ≤ d) (hb : d ≤ (b:ℝ)/mesh) (hb' : b ≤ 115200)
    (hh : h ∣ 6000) (hn : n*h ≤ 720000) (hc : sum a b q h n < scale*mesh) :
    Column d ((q:ℝ)/100) 0 (((n*h:ℕ):ℝ)/mesh)
      ((h:ℝ)/mesh*((sum a b q h n:ℝ)/scale)) := by
  induction n with
  | zero =>
    simp only [sum,Nat.zero_mul,Nat.cast_zero,zero_div,mul_zero]
    constructor <;> simp
  | succ i ih =>
    have hj := Nat.mul_le_mul_right h (Nat.le_succ i)
    have hv : sum a b q h i < scale*mesh := by rw [sum] at hc;omega
    have hr := ih (hj.trans hn) hv
    have hl : plus a b q (i*h) ((i+1)*h)+minus a b q (i*h) ((i+1)*h) < scale*mesh := by
      rw [sum] at hc;omega
    have hy : ((i*h:ℕ):ℝ)/mesh ≤ (((i+1)*h:ℕ):ℝ)/mesh :=
      div_le_div_of_nonneg_right (by exact_mod_cast hj) mesh_pos.le
    have hu := column_of hy (fun z hz =>
      two_charges hd ha hb hb' hh hz.1 hz.2 hn rfl rfl hl)
    convert Column.join (div_nonneg (Nat.cast_nonneg _) mesh_pos.le) hy hr hu using 1
    rw [sum]
    push_cast
    ring

theorem coverage {a b q h n m : ℕ} (hd : 0 < d)
    (ha : (a:ℝ)/mesh ≤ d) (hb : d ≤ (b:ℝ)/mesh) (hb' : b ≤ 115200)
    (hh : h ∣ 6000) (hn : n*h = 720000) (hm : m < 10000000)
    (hc : checkGrid a b q h n m = true) :
    Column d ((q:ℝ)/100) 0 6 ((m:ℝ)/10000000) := by
  have hp : 0 < h := Nat.pos_of_ne_zero (by intro hu;rw [hu,mul_zero] at hn;omega)
  have ht := of_decide_eq_true hc
  have hu : sum a b q h n < scale*mesh := by
    have h1 := (Nat.le_mul_of_pos_right (sum a b q h n) hp).trans ht
    norm_num [mesh,scale] at h1 ⊢
    omega
  have he := columns hd ha hb hb' hh hn.le hu
  rw [hn] at he
  have hj : ((720000:ℕ):ℝ)/mesh=6 := by norm_num [mesh]
  rw [hj] at he
  refine ⟨he.pos,he.int,he.cap.trans ?_⟩
  have hk : (sum a b q h n:ℝ)*h ≤ (m:ℝ)*120000*1000 := by
    exact_mod_cast (show sum a b q h n*h ≤ m*120000*1000 from ht)
  norm_num [mesh,scale]
  linarith only [hk]

end Wits.Gaussian.Local.Low.GridBound

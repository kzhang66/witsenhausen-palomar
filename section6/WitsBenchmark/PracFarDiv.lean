/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFarGrid_M
public import WitsBenchmark.PracFarEstimate

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def knot (i : ℕ) : ℝ := (i:ℝ)/40
def wall (j : ℕ) : ℝ := (j:ℝ)/40-4

theorem floor_above (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a:ℝ) / b ≤ 1+((a/b:ℕ):ℝ) := by
  apply le_of_lt
  rw [div_lt_iff₀ (by positivity)]
  exact_mod_cast show a < (1+a/b)*b by
    have h1 := Nat.mod_lt a hb
    have h2 := Nat.mod_add_div a b
    rw [add_mul,one_mul,mul_comm (a/b)]
    omega

theorem floor_below (a b : ℕ) : ((a/b:ℕ):ℝ)*b ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a b

theorem low_round (n : ℕ) :
    0.46+4.2/(1+1.30*(1+(21*(n:ℝ))/12800)^64) ≤ (floorH n:ℝ)/10000 := by
  let A := 12800^64
  let B := (12800+21*n)^64
  have he : (1+21*(n:ℝ)/12800)^64 = (B:ℝ)/A := by
    unfold A B
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_mul]
    simp only [Nat.cast_ofNat]
    rw [← div_pow]
    congr 1
    ring
  rw [he]
  have ha : 0 < (A:ℝ) := by unfold A; positivity
  have h1 := floor_above (420000*A) (b:=10*A+13*B) (by unfold A;positivity)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at h1
  have h2 : 10000* (4.2/(1+1.30*(B:ℝ)/A)) =
      ((420000:ℕ):ℝ)*A/(((10:ℕ):ℝ)*A+((13:ℕ):ℝ)*B) := by
    norm_num
    field_simp
    ring
  change _ ≤ ((4601+420000*A/(10*A+13*B):ℕ):ℝ)/10000
  rw [Nat.cast_add,← mul_div_assoc]
  norm_num only [Nat.cast_ofNat] at h1 h2 ⊢
  linarith only [h1,h2]

end Wits.Gaussian.Local.Low.Far

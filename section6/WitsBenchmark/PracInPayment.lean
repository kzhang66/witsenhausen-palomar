/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInSum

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

variable {j : ℕ} {b : Region} {c d : Tune} {A : List ℤ} {v w : ℤ}
def band (b : Region) := Icc ((b.lo:ℝ)/10) ((b.hi:ℝ)/10)
def price (v : ℤ) := (v:ℝ)/10000

theorem signed_product (hc : D ∈ band b) (e : ℤ) :
    (min (b.lo*e) (b.hi*e):ℤ) ≤ 10*D*(e:ℝ) := by
  rw [Int.cast_min,Int.cast_mul,Int.cast_mul]
  rcases le_total 0 (e:ℝ) with he|he
  · exact min_le_of_left_le (mul_le_mul_of_nonneg_right (by linarith only [hc.1]) he)
  exact min_le_of_right_le (mul_le_mul_of_nonpos_right (by linarith only [hc.2]) he)

theorem valid_budget (hd : D ∈ band b) (h : valid A b c j v = true) :
    regular c ∧ price v ≤
      1 + readSum A b c j 560 - 0.0001 + 0.08*size c.eta*D := by
  simp only [valid,decide_eq_true_eq] at h
  obtain ⟨hl,hr,hk,hu,he⟩ := h
  constructor
  · have hl' : (-700:ℝ) ≤ c.eta := by exact_mod_cast hl
    have hr' : (c.eta:ℝ) ≤ 700 := by exact_mod_cast hr
    unfold regular size
    exact ⟨abs_le.mpr ⟨by linarith only [hl'],by linarith only [hr']⟩,by positivity,by positivity⟩
  have ht : 0 < (total:ℝ) := by norm_num [total,amp]
  have hm := mul_le_mul_of_nonneg_right (signed_product hd c.eta) ht.le
  have hf := (Int.cast_le (R:=ℝ)).mpr he
  simp only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_one,Int.cast_ofNat] at hf
  rw [Int.cast_min,Int.cast_mul,Int.cast_mul] at hm
  rw [Int.cast_min,Int.cast_mul,Int.cast_mul] at hf
  unfold price readSum money size
  apply le_of_mul_le_mul_right _ ht
  have hq := div_mul_cancel₀ (regionSum A b c j 560:ℝ) ht.ne'
  linarith only [hf,hm,hq]

end Wits.Gaussian.Local.Low.Incoming

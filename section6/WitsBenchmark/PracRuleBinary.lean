/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleHorner

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Local.Numbers

def eval43 (a : ℤ) := (stage a 43).1*(S:ℤ)/(stage a 43).2

def iterateSq (a : ℤ) : ℕ → ℤ
  | 0 => a
  | k+1 => let u := iterateSq a k
           u*u/(S:ℤ)

def expLo (x : ℝ) := iterateSq (eval43 (round (x/1024))) 10

theorem floor_divided {a b : ℤ} (hb : 0 < b) :
    ⌊(a:ℝ)/(b:ℝ)⌋ = a/b := by
  have hp : (0:ℝ)<b := Int.cast_pos.mpr hb
  rw [Int.floor_eq_iff,le_div_iff₀ hp,div_lt_iff₀ hp]
  exact ⟨by exact_mod_cast Int.ediv_mul_le a hb.ne',by exact_mod_cast Int.lt_ediv_add_one_mul_self a hb⟩

theorem eval_exact (a : ℤ) :
    eval43 a = round (partialSum (cents a) 44) := by
  rw [round,horner_exact,ratio,div_mul_eq_mul_div]
  have he : ((stage a 43).1:ℝ)*(S:ℝ)=(((stage a 43).1*(S:ℤ):ℤ):ℝ) := by push_cast;rfl
  rw [he,floor_divided (stage_pos a le_rfl)]
  rfl

theorem fixed_product (u v : ℤ) :
    cents (u*v/(S:ℤ))=snapped (cents u*cents v) := by
  have hs := positive
  have he : cents u*cents v*S = ((u*v:ℤ):ℝ)/((S:ℤ):ℝ) := by
    unfold cents;push_cast;field_simp
  rw [snapped,round,he,floor_divided (by norm_num [S] : 0 < (S:ℤ))]

theorem square_formula (a : ℤ) (j : ℕ) :
    cents (iterateSq a (j+1))=snapped ((cents (iterateSq a j))^2) := by
  rw [iterateSq,pow_two,fixed_product]

theorem fixed_base (hx : -200 ≤ x) (hu : x ≤ 0) :
    |snapped (x/1024)| ≤ 0.2 ∧ snapped (x/1024) ≤ x/1024 := by
  obtain ⟨h1,h2⟩ := round_interval (x/1024)
  exact ⟨abs_le.mpr ⟨by linarith only [h2,hx,unit_small], by linarith only [h1,hu]⟩,h1⟩

theorem exp_move (hy : y ≤ x) (hx : x ≤ 0) :
    exp x - exp y ≤ x-y := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,show x+(y-x)=y by ring] at he
  nlinarith only [he,mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hx) (sub_nonneg.mpr hy)]

end Wits.Gaussian.Reference.Rule

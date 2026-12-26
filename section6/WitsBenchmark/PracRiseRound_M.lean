/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracRisePade

@[expose] public section

/-! ### PracRiseRound -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Rise
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters Trace
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {m₀ d₀ q : ℤ}
theorem round_le {a b : ℤ} (hb : 0 < (b:ℝ)) :
    (a:ℝ) / b ≤ ((-(-a / b):ℤ):ℝ) := by
  have hh : 0 < b := by exact_mod_cast hb
  have h : ((-a / b:ℤ):ℝ)*b ≤ -(a:ℝ) := by exact_mod_cast Int.ediv_mul_le (-a) hh.ne'
  rw [div_le_iff₀ hb,Int.cast_neg]
  linarith only [h]

theorem round_upper (hd : 0 < d₀) (hx : point q ≤ 12) :
    (m₀:ℝ)/d₀ * exp (point q) ≤ val (roundTop m₀ d₀ q) := by
  have hp : (0:ℝ) < d₀ := by exact_mod_cast hd
  have hn := ratio_pos q
  unfold roundTop val
  rw [le_div_iff₀ (by norm_num)]
  split
  next hm =>
    rw [show ∀ m a b : ℤ, -m*scale*a/b = - (m*scale*a)/b from fun _ _ _ => by rw [neg_mul,neg_mul]]
    apply le_trans _ (round_le (by rw [Int.cast_mul,Int.cast_pow];positivity))
    rw [le_div_iff₀ (by rw [Int.cast_mul,Int.cast_pow];positivity)]
    simp only [scale,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    have h : (m₀:ℝ) < 0 := by exact_mod_cast hm
    have he := mul_le_mul_of_nonpos_left (exp_lower q) h.le
    rw [show (m₀:ℝ)/d₀*exp (point q)*1000000000*(d₀*(Q q:ℝ)^4) =
      1000000000*((m₀:ℝ)*(exp (point q)*(Q q:ℝ)^4)) by field_simp;try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply];ring]
    linarith only [he]
  next hm =>
    have hb := num_pos (q:=-q) (by rw [show point (-q) = -point q by simp [point,neg_div]];linarith only [hx])
    rw [show ∀ m a b : ℤ, -m*scale*a/b = - (m*scale*a)/b from fun _ _ _ => by rw [neg_mul,neg_mul]]
    apply le_trans _ (round_le (by rw [Int.cast_mul,Int.cast_pow];positivity))
    rw [le_div_iff₀ (by rw [Int.cast_mul,Int.cast_pow];positivity)]
    simp only [scale,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    have h : (0:ℝ) ≤ m₀ := by exact_mod_cast (le_of_not_gt hm)
    have he := mul_le_mul_of_nonneg_left (exp_higher hx) h
    rw [show (m₀:ℝ)/d₀*exp (point q)*1000000000*(d₀*(P (-q):ℝ)^4) =
      1000000000*((m₀:ℝ)*(exp (point q)*(P (-q):ℝ)^4)) by field_simp]
    linarith only [he]

end Wits.Gaussian.Local.Low.Rise
end
end

/-! ### PracRiseRules -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Rise
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters Trace
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {a₁ a₂ a₃ a₄ a₅ a₆ : ℤ} {U : Band} {W : Attempt}

theorem read_le : read a₁ ≤ read a₂ ↔ a₁ ≤ a₂ := by
  rw [read,read,div_le_div_iff_of_pos_right (by norm_num)]
  exact Int.cast_le

theorem read_lt : read a₁ < read a₂ ↔ a₁ < a₂ := by
  rw [read,read,div_lt_div_iff_of_pos_right (by norm_num)]
  exact Int.cast_lt

theorem read_pos : 0 < read a₁ ↔ 0 < a₁ := by
  rw [read,lt_div_iff₀ (by norm_num),zero_mul]
  exact Int.cast_pos

theorem val_max (a₁ a₂ : ℤ) : val (max a₁ a₂) = max (val a₁) (val a₂) := by
  unfold val
  rw [Int.cast_max,max_div_div_right (by norm_num)]

theorem arg_eq (a₁ a₂ a₃ : ℤ) :
    point (arg a₁ a₂ a₃) = read a₃*read a₁-(read a₃)^2/2 := by
  unfold point read arg
  push_cast;ring

theorem peak_eq (a₁ a₂ a₃ a₄ : ℤ) :
    let x := max (read a₄) (read a₁+read a₃)
    point (peak a₁ a₂ a₃ a₄) = x*read a₁-x^2/2+read a₃*(x-read a₂)-1 := by
  have he : read (max a₄ (a₁+a₃)) = max (read a₄) (read a₁+read a₃) := by
    unfold read
    rw [Int.cast_max,Int.cast_add,← max_div_div_right (by norm_num),add_div]
  dsimp only
  rw [← he]
  unfold point peak liftArg arg den read
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat];ring

theorem point_sub (a₁ a₂ : ℤ) : point (a₁-a₂) = point a₁-point a₂ := by
  simp [point,sub_div]

theorem exp_offset (U : Band) (a₁ : ℤ) :
    exp (-point (offset U a₁)) = kernel (read U.base) (read a₁) := by
  unfold point read kernel offset
  congr 1
  push_cast;ring

theorem offset_pos (h : 0 < U.base) (hx : 0 ≤ a₁) : 0 ≤ point (offset U a₁) := by
  unfold point offset;positivity

theorem kernel_bound {a₁ : ℤ} (h : 0 < U.base) (hx : 0 ≤ a₁) (hs : read a₁ ≤ s) :
    kernel (read U.base) s ≤ exp (-point (offset U a₁)) := by
  rw [exp_offset]
  exact kernel_drop (read_pos.mpr h).le (by unfold read;positivity) hs

theorem roof_pos (U : Band) (a₁ : ℤ) : 0 < read (roof U a₁) :=
  read_pos.mpr (lt_of_lt_of_le (by decide : (0:ℤ)<600) (le_max_left ..))

theorem roof_ge (h : 0 < U.k) (a₁ : ℤ) :
    max 0.06 (read a₁ / read U.k) ≤ read (roof U a₁) := by
  refine max_le (le_trans (by norm_num [read] : (0.06:ℝ) ≤ read 600)
    (read_le.mpr (le_max_left ..))) ?_
  apply le_trans _ (read_le.mpr (le_max_right ..))
  have ho := Int.lt_ediv_add_one_mul_self (10000*a₁) h
  have he : (10000:ℝ)*a₁ < (((10000*a₁)/U.k:ℤ)+1:ℤ)* (U.k:ℝ) := by exact_mod_cast ho
  rw [div_le_iff₀ (read_pos.mpr h)]
  unfold read
  push_cast at he ⊢
  linarith only [he]

end Wits.Gaussian.Local.Low.Rise
end
end

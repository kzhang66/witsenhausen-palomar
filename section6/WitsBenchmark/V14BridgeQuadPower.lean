/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeQuadLine_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
open Real
def rep : ℕ := 30
def truncSq (m : ℕ) : ℕ → ℕ
  | 0 => m
  | n+1 => let z := truncSq m n; z*z/10^24

def lower (a : ℤ) : ℤ := truncSq (S+a/(2^rep:ℤ)).toNat rep
def upper (a : ℤ) := S*S / lower (-a) + 1
def centerExp (a : ℤ) : Line := ⟨lower a,0,upper a-lower a⟩

theorem trunc_le (m n : ℕ) : (truncSq m n:ℝ) / S ≤ ((m:ℝ) / S) ^ (2^n:ℕ) := by
  induction n with
  | zero => simp [truncSq]
  | succ n ih =>
    rw [pow_succ,pow_mul,sq]
    apply le_trans _ (mul_self_le_mul_self (div_nonneg (Nat.cast_nonneg _) spos.le) ih)
    rw [truncSq,div_mul_div_comm]
    let z := truncSq m n
    have h : ((z*z/10^24:ℕ):ℝ)*S ≤ (z:ℝ)*z := by
      have he : ((10^24:ℕ):ℝ) = S := by norm_num [S]
      rw [←he]
      exact_mod_cast Nat.div_mul_le_self (z*z) (10^24)
    rw [div_le_div_iff₀ spos (mul_pos spos spos)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h spos.le)
    ring

theorem init_le (a : ℤ) :
    ((S+a/(2^rep:ℤ)).toNat:ℝ)/S ≤ exp ((a:ℝ)/S/((2^rep:ℕ):ℝ)) := by
  rcases le_total 0 (S+a/(2^rep:ℤ)) with h|h
  · apply le_trans _ (Real.add_one_le_exp _)
    have hd : (((a/(2^rep:ℤ)):ℤ):ℝ)*((2^rep:ℕ):ℝ) ≤ a := by
      exact_mod_cast Int.ediv_mul_le a (by positivity : (2^rep:ℤ) ≠ 0)
    have hc : ((S+a/(2^rep:ℤ)).toNat:ℝ) = S+((a/(2^rep:ℤ)):ℤ) := by
      exact_mod_cast Int.toNat_of_nonneg h
    rw [hc,add_div,div_self spos.ne',add_comm,div_right_comm (a:ℝ)]
    exact add_le_add (div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr hd) spos.le) le_rfl
  rw [Int.toNat_eq_zero.mpr h,Nat.cast_zero,zero_div]
  exact (exp_pos _).le

theorem lower_ok (a : ℤ) : (lower a:ℝ) ≤ S*exp ((a:ℝ)/S) := by
  rw [mul_comm,←div_le_iff₀ spos,lower,Int.cast_natCast]
  apply (trunc_le _ _).trans
  have hn := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) spos.le) (init_le a) (2^rep:ℕ)
  rwa [←exp_nat_mul,mul_div_cancel₀ _ (by positivity : ((2^rep:ℕ):ℝ) ≠ 0)] at hn

theorem upper_ok {a : ℤ} (h : 0 < lower (-a)) : (S:ℝ)*exp ((a:ℝ)/S) ≤ upper a := by
  have hh := lower_ok (-a)
  rw [Int.cast_neg,neg_div,exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at hh
  have he : (S:ℝ)*S ≤ (upper a:ℝ)*lower (-a) := by
    exact_mod_cast (Int.lt_ediv_add_one_mul_self (S*S) h).le
  apply le_of_mul_le_mul_right _ (Int.cast_pos.mpr h)
  rw [mul_assoc,mul_comm (exp _)]
  exact (mul_le_mul_of_nonneg_left hh spos.le).trans he

theorem center_ok {a : ℤ} (h : 0 < lower (-a)) (t : ℝ) :
    Enc (centerExp a) t (exp ((a:ℝ)/S)) := by
  simp only [Enc,centerExp,Int.cast_zero,Int.cast_sub,zero_mul,add_zero]
  rw [abs_of_nonneg (sub_nonneg.mpr (lower_ok _))]
  exact sub_le_sub (upper_ok h) le_rfl
end Wits.Gaussian.V14.CheckedQuad

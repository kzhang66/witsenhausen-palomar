/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreMass

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Grid
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
def unit : ℕ := 20000*100000000000000*65536
def down : ℕ → ℕ → ℕ
 | 0,t => unit-t*100000000000000
 | n+1,t => (down n t)^2 / unit

theorem unit_pos : (0:ℝ) < unit := by norm_num [unit]
theorem floor_le (a b : ℕ) : ((a/b:ℕ):ℝ) * (b:ℝ) ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a b

/-- A lower exponential enclosure. The subtraction at the first step
    saturates at zero. Every subsequent squaring also rounds down. -/
theorem down_safe (n t : ℕ) :
    (down n t:ℝ)/unit ≤ Real.exp (-(t:ℝ)/20000/65536*2^n) := by
  induction n with
  | zero =>
    rw [down]
    by_cases h : t*100000000000000 ≤ unit
    · rw [Nat.cast_sub h,Nat.cast_mul]
      refine le_trans ?_ (Real.add_one_le_exp _)
      norm_num [unit]
      linarith
    · rw [Nat.sub_eq_zero_of_le (not_le.mp h).le,Nat.cast_zero,zero_div]
      exact (Real.exp_pos _).le
  | succ n ih =>
    rw [down,pow_succ (2:ℝ) n,←mul_assoc, mul_comm _ (2:ℝ),two_mul,Real.exp_add,←sq]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ih 2)
    rw [div_pow,div_le_div_iff₀ unit_pos (pow_pos unit_pos _),sq (unit:ℝ),←mul_assoc]
    have e := floor_le (down n t ^ 2) unit
    rw [Nat.cast_pow] at e
    exact mul_le_mul_of_nonneg_right e unit_pos.le

theorem exp_floor (t : ℕ) : (down 16 t:ℝ)/unit ≤ Real.exp (-(t:ℝ)/20000) := by
  convert down_safe 16 t using 2
  ring

def odds (U m j : ℕ) := m*down 16 ((U-4449)*(U-4449-10*j))
def amp (L U m j : ℕ) := (L-4516)*100*odds U m j/(unit+odds U m j)
def item (L U m j : ℕ) :=
  if 200000 ≤ j * amp L U m j then (amp L U m j)^2 * 3989 * down 16 (25*(j+1)^2)
  else 0
def base : ℕ := 20*1000000000000*unit
def total (L U m : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => total L U m n + item L U m (20+n)

def checked (L U m floor : ℕ) : Prop := floor*base ≤ total L U m 50 * 1000
instance (L U m floor : ℕ) : Decidable (checked L U m floor) :=
  Nat.decLe (floor*base) (total L U m 50 * 1000)

end Wits.Gaussian.V14.Inward.Reach.Grid

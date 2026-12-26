/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleAngle_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def abscissa (c : Node) := (c.1:ℝ)/scale
def weight (c : Node) := (c.2:ℝ)/scale

def applyTo : List Node → (ℝ → ℝ) → ℝ
  | [], _ => 0
  | c::cs, f => weight c * f (abscissa c) + applyTo cs f

def quadrature := applyTo nodes

theorem scale_positive : (0:ℝ) < scale := by norm_num [scale]

theorem proper {c : Node} (hc : c ∈ nodes) :
    |abscissa c| < 1 ∧ 0.002 < weight c ∧ weight c < 1 := by
  obtain ⟨h1,h2,h3⟩ := each_node hc
  have hp := scale_positive
  unfold abscissa weight
  rw [abs_div,abs_of_pos hp,div_lt_one hp,lt_div_iff₀ hp,div_lt_one hp]
  have ha : ((c.1.natAbs:ℕ):ℝ) < scale := by exact_mod_cast h1
  rw [Nat.cast_natAbs,Int.cast_abs] at ha
  have hb : 2*(scale:ℝ) < 1000*c.2 := by exact_mod_cast h2
  exact ⟨ha,by linarith,by exact_mod_cast h3⟩

theorem moment_scale (xs : List Node) (n : ℕ) :
    applyTo xs (fun z => z^n) = (totalPower n xs:ℝ)/(scale:ℝ)^(n+1) := by
  induction xs with
  | nil => simp [totalPower,applyTo]
  | cons c cs ih =>
    have hs : totalPower n (c::cs) = c.2*c.1^n+totalPower n cs := by simp [totalPower]
    rw [applyTo,ih,hs,weight,abscissa,pow_succ]
    push_cast
    have hp := scale_positive
    (simp only [div_pow,mul_pow]; field_simp)

def residue (n : ℕ) : ℤ := if n%2=0 then 2 else 0

theorem verified_moment (hi : i < 96) :
    |((i:ℝ)+1)*(totalPower i nodes:ℝ)-(residue i:ℝ)*(scale:ℝ)^(i+1)| * 10^76 <
    ((i:ℝ)+1)*(scale:ℝ)^(i+1) := by
  have h : (((i:ℤ)+1)*totalPower i nodes - residue i*(scale:ℤ)^(i+1)).natAbs * 10^76 <
      (i+1)*scale^(i+1) := of_decide_eq_true (check_each hi)
  have hh := (Nat.cast_lt (α:=ℝ)).mpr h
  rw [Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs] at hh
  norm_num at hh ⊢
  exact hh

end Wits.Gaussian.Reference.Rule

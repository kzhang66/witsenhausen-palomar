/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRulePoly

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def alternate : List ℤ → ℤ
  | [] => 0
  | [n] => n
  | n::_::ns => n - alternate ns

def arcScale : ℕ := 8*10^20

def decimal (n : ℤ) := (n:ℝ)/arcScale

theorem zero_rec (n : ℕ) :
    Real.cos (((n+2:ℕ):ℝ)*Real.arccos 0) = -Real.cos ((n:ℝ)*Real.arccos 0) := by
  rw [← cos_rec,Real.cos_arccos (by norm_num) (by norm_num)]
  ring

theorem zero_alternate (l : List ℤ) (n : ℕ) :
    cheb n (l.map decimal) 0 = decimal (alternate l)*Real.cos ((n:ℝ)*Real.arccos 0) +
      decimal (alternate l.tail)*Real.cos (((n+1:ℕ):ℝ)*Real.arccos 0) := by
  induction l using alternate.induct generalizing n with
  | case1 => simp [cheb,alternate,decimal]
  | case2 m => simp [cheb,alternate,decimal]
  | case3 m k l ih =>
    simp only [List.map_cons,List.tail_cons,cheb,ih (n+2)]
    have hd : ∀ (a : ℤ) (u : List ℤ), alternate (a::u)=a-alternate u.tail := by
      intro a u
      cases u <;> simp [alternate]
    rw [alternate,hd k,zero_rec n,show n+2+1=n+1+2 by omega,zero_rec (n+1)]
    unfold decimal
    push_cast
    ring

theorem at_anchor (l : List ℤ) :
    cheb 0 (l.map decimal) ((3.29462462351828166-3.29462462351828166)/0.004) =
      decimal (alternate l) := by
  rw [sub_self,zero_div,zero_alternate]
  simp [Real.cos_arccos]

end Wits.Gaussian.Reference.Rule

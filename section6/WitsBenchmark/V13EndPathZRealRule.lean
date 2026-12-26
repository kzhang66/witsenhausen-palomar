/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZMoments

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


def ruleNode (j : Fin 48) := (rootW j:ℝ)/meshScale
def ruleCoeff (j : Fin 48) := (weightW j:ℝ)/meshScale
def discreteW (f : ℝ → ℝ) := ∑ j, ruleCoeff j*f (ruleNode j)
def referenceW (f : ℝ → ℝ) := ∫ x in (-1:ℝ)..1, f x

theorem ruleScale_pos : 0 < (meshScale:ℝ) := by norm_num [meshScale]

theorem nodes_checked (j : Fin 48) : 0.002 < ruleCoeff j ∧ |ruleNode j| < 1 := by
  have hw : 500*(weightW j:ℝ) > (meshScale:ℝ) ∧ |(rootW j:ℝ)| < (meshScale:ℝ) := by
    exact_mod_cast rule_spacing.2.1 j
  rw [ruleCoeff,ruleNode,abs_div,abs_of_pos ruleScale_pos,lt_div_iff₀ ruleScale_pos,
    div_lt_iff₀ ruleScale_pos]
  constructor <;> linarith

theorem rule_steps (j : Fin 47) :
    0 < ruleNode j.succ-ruleNode j.castSucc ∧ ruleNode j.succ-ruleNode j.castSucc < 1/13 := by
  have hw : 0 < (rootW j.succ:ℝ)-rootW j.castSucc ∧
      13*((rootW j.succ:ℝ)-rootW j.castSucc) < (meshScale:ℝ) := by
    exact_mod_cast rule_spacing.1 j
  rw [ruleNode,ruleNode,←sub_div,div_lt_iff₀ ruleScale_pos]
  exact ⟨div_pos hw.1 ruleScale_pos,by linarith⟩

theorem extreme_nodes : ruleNode 0-(-1) < 0.002 ∧ 1-ruleNode 47 < 0.002 := by
  have hw : 500*((rootW 0:ℝ)+meshScale) < (meshScale:ℝ) ∧
      500*((meshScale:ℝ)-rootW 47) < (meshScale:ℝ) := by
    exact_mod_cast rule_spacing.2.2
  rw [ruleNode,ruleNode,sub_lt_iff_lt_add,sub_lt_comm,div_lt_iff₀ ruleScale_pos,
    lt_div_iff₀ ruleScale_pos]
  constructor <;> linarith

theorem monomial_discrete (n : ℕ) :
    discreteW (fun x => x^n) = (weightedInteger n:ℝ)/(meshScale:ℝ)^(n+1) := by
  rw [weightedInteger,Int.cast_sum,Finset.sum_div]
  unfold discreteW
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [ruleCoeff,ruleNode,Int.cast_mul,Int.cast_pow,div_pow,div_mul_div_comm,pow_succ']

theorem monomial_exact (n : ℕ) :
    referenceW (fun x => x^n) = (targetMoment n:ℝ)/((n:ℝ)+1) := by
  rw [referenceW,integral_pow,one_pow,targetMoment]
  push_cast
  rfl

theorem rule_moments (n : ℕ) (hn : n < 96) :
    |discreteW (fun x => x^n)-referenceW (fun x => x^n)| < 1/(10:ℝ)^76 := by
  have he : |(weightedInteger n:ℝ)*(n+1:ℝ)-(targetMoment n:ℝ)*(meshScale:ℝ)^(n+1)| * 10^76 <
      (n+1:ℝ)*(meshScale:ℝ)^(n+1) := by
    have hw := moments_checked ⟨n,hn⟩
    unfold passes at hw
    exact_mod_cast hw
  have hp := ruleScale_pos
  have hd (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) :
      a/b-c/d = (a*d-c*b)/(b*d) := by field_simp
  rw [monomial_discrete,monomial_exact,hd _ _ _ _ (by positivity) (by positivity),
    abs_div,abs_of_pos (by positivity : 0 < (meshScale:ℝ)^(n+1)*((n:ℝ)+1)),
    div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm ((meshScale:ℝ)^(n+1))]
  exact he

end Wits.Gaussian.V13.FixedPath

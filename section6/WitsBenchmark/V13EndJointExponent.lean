/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Wits.V11Growth
public import Wits.RemoteReflect

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Wits.Gaussian.V13.EqualMix
open Parameters V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500
variable {p : Parameters} {A B g : ℝ → ℝ} {a b y : ℝ}

open Real (exp)
variable {z : ℝ}

theorem exp_base (hz : 0 ≤ z) : 1-z ≤ exp (-z) ∧ exp (-z) ≤ (1+z)⁻¹ := by
  refine ⟨by linarith [Real.add_one_le_exp (-z)],?_⟩
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp z])

theorem exp_sandwich {n : ℕ} (hz : 0 ≤ z) (ht : z < n) :
    (1-z/n)^n ≤ exp (-z) ∧ exp (-z) ≤ ((1+z/n)^n)⁻¹ := by
  have hn := hz.trans_lt ht
  have he : exp (-z) = exp (-(z/n))^n := by
    rw [←Real.exp_nat_mul]
    congr 1
    field_simp
  rw [he,←inv_pow]
  obtain ⟨h,k⟩ := exp_base (div_nonneg hz hn.le)
  exact ⟨pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hn).mpr ht.le)) h n,
    pow_le_pow_left₀ (Real.exp_pos _).le k n⟩

def U : ℕ := 2^84
def up (x n : ℕ) := (x+(n-1))/n

theorem up_le (x : ℕ) {n : ℕ} (hn : 0 < n) :
    (x:ℝ)/n ≤ up x n := by
  rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)]
  have h₁ := Nat.div_add_mod (x+(n-1)) n
  have h₂ := Nat.mod_lt (x+(n-1)) hn
  have h₃ : x ≤ up x n*n := by unfold up;rw [mul_comm];omega
  exact_mod_cast h₃

theorem down_le (x : ℕ) {n : ℕ} (hn : 0 < n) :
    ((x/n:ℕ):ℝ) ≤ (x:ℝ)/n := by
  rw [le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)]
  exact_mod_cast Nat.div_mul_le_self x n

def sqDown (x : ℕ) := x^2/U
def sqUp (x : ℕ) := up (x^2) U

theorem upos : 0 < U := by decide
theorem uR : 0 < (U:ℝ) := by exact_mod_cast upos

theorem round_square {l h : ℕ} (hl : (l:ℝ)/U ≤ z) (hh : z ≤ (h:ℝ)/U) :
    (sqDown l:ℝ)/U ≤ z^2 ∧ z^2 ≤ (sqUp h:ℝ)/U := by
  have hn : 0 ≤ (l:ℝ)/U := div_nonneg (by positivity) uR.le
  have hu := down_le (l^2) upos
  have hv := up_le (h^2) upos
  rw [Nat.cast_pow] at hu hv
  rw [sqDown,sqUp]
  refine ⟨(div_le_div_of_nonneg_right hu uR.le).trans ?_,le_trans ?_
    (div_le_div_of_nonneg_right hv uR.le)⟩
  · convert pow_le_pow_left₀ hn hl 2 using 1
    ring
  · convert pow_le_pow_left₀ (hn.trans hl) hh 2 using 1
    ring
end Wits.Gaussian.V13.EqualMix

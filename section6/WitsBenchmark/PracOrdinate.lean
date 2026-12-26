/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMultiplier

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Route
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

def axis (i : ℕ) := (i:ℝ)^2

structure Grid (Y : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ Y i
  up : ∀ i, i < 256 → Y i ≤ Y (i+1)
  down : ∀ i, i < 256 → Y (i+1)*axis i ≤ Y i*axis (i+1)

variable {i j : ℕ} {Y : ℕ → ℝ}

theorem axis_step (i : ℕ) : axis i < axis (i+1) := by
  unfold axis
  exact pow_lt_pow_left₀ (by exact_mod_cast Nat.lt_succ_self i) (by positivity) (by decide)

theorem axis_pos (hi : 0 < i) : 0 < axis i := by unfold axis;positivity

theorem Grid.rising (h : Grid Y) (hij : i ≤ j) (hj : j ≤ 256) : Y i ≤ Y j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (ih (by omega)).trans (h.up k (by omega))

theorem Grid.falling (h : Grid Y) (hi : 0 < i) (hij : i ≤ j) (hj : j ≤ 256) :
    Y j/axis j ≤ Y i/axis i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    apply le_trans _ (ih (by omega))
    exact (div_le_div_iff₀ (axis_pos (by omega)) (axis_pos (by omega))).mpr (h.down k (by omega))

def gradient (Y : ℕ → ℝ) (i : ℕ) := (Y (i+1)-Y i)/(axis (i+1)-axis i)
def offset (Y : ℕ → ℝ) (i : ℕ) := Y i-gradient Y i*axis i
def fee (Y : ℕ → ℝ) (i : ℕ) (m n : ℝ) := m*offset Y i+n*gradient Y i

def Fits (i : ℕ) (m n : ℝ) : Prop :=
  i < 256 ∧ 0 ≤ m ∧ 0 ≤ n ∧ m*axis i ≤ n ∧ n ≤ m*axis (i+1)

theorem slope_safe (h : Grid Y) (hi : i < 256) : 0 ≤ gradient Y i ∧ 0 ≤ offset Y i := by
  have hh := sub_pos.mpr (axis_step i)
  refine ⟨div_nonneg (sub_nonneg.mpr (h.up i hi)) hh.le,?_⟩
  rw [offset,sub_nonneg,gradient,div_mul_eq_mul_div,div_le_iff₀ hh]
  linarith only [h.down i hi]

theorem offset_next (Y : ℕ → ℝ) (i : ℕ) :
    offset Y i = Y (i+1)-gradient Y i*axis (i+1) := by
  have hh : gradient Y i * (axis (i+1)-axis i) = Y (i+1)-Y i :=
    div_mul_cancel₀ _ (sub_pos.mpr (axis_step i)).ne'
  rw [offset];linarith only [hh]

theorem fee_lower (Y : ℕ → ℝ) (i : ℕ) (m n : ℝ) :
    fee Y i m n = m*Y i+(n-m*axis i)*gradient Y i := by rw [fee,offset];ring

theorem fee_upper (Y : ℕ → ℝ) (i : ℕ) (m n : ℝ) :
    fee Y i m n = m*Y (i+1)+(n-m*axis (i+1))*gradient Y i := by rw [fee,offset_next];ring

end Wits.Gaussian.Local.Route

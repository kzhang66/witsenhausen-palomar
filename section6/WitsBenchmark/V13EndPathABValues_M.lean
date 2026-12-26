/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathABChecked

@[expose] public section

/-! ### V13EndPathABValues -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

def phaseZoom : ℝ := 0.000030625
def phaseRatio : ℝ := 0.00000875
def Taylor7c (F : ℂ → ℂ) (n : ℕ) := phaseZoom^n*tcoeff F n
def Tvalue (F : ℂ → ℂ) (n : ℕ) (r : ℝ) := Taylor7c F n*r^n
def Trate (F : ℂ → ℂ) (n : ℕ) (r : ℝ) := Taylor7c F n*(n*r^(n-1))
def fineRow (f : ℝ → ℝ) (r : ℝ) := f (phaseZoom*r)

theorem bound_Tc (h : DiskBound f F (10^8)) (n : ℕ) :
    |Taylor7c F n| ≤ 10^8*phaseRatio^n := by
  rw [Taylor7c,abs_mul,abs_pow,abs_of_pos (by norm_num [phaseZoom] : 0 < phaseZoom)]
  refine (mul_le_mul_of_nonneg_left (h.coefficient n) (by unfold phaseZoom;positivity)).trans ?_
  rw [mul_left_comm,←mul_pow,show phaseZoom*(3.5:ℝ)⁻¹ = phaseRatio by norm_num [phaseZoom,phaseRatio]]

theorem phase_series (h : DiskBound f F (10^8)) (hr : |r| ≤ 2) :
    HasSum (fun n => Tvalue F n r) (fineRow f r) := by
  have hx : |phaseZoom*r| ≤ 1.001 := by
    rw [phaseZoom,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.000030625)]
    linarith
  have hh := h.sum_series hx
  have he : (fun n => Tvalue F n r) = fun n => (phaseZoom*r)^n*tcoeff F n := by
    funext n
    rw [Tvalue,Taylor7c,mul_pow]
    ring
  rw [he];exact hh

theorem fine_value_tail (h : DiskBound f F (10^8)) (hr : |r| ≤ 1) :
    |fineRow f r-∑ n ∈ Finset.range 7, Tvalue F n r| < 1/10^26 := by
  have hx : |phaseZoom*r| ≤ phaseZoom := by
    rw [abs_mul,abs_of_pos (by norm_num [phaseZoom] : 0 < phaseZoom)]
    exact mul_le_of_le_one_right (by norm_num [phaseZoom]) hr
  have he : ∑ n ∈ Finset.range 7, Tvalue F n r = truncW F 7 (phaseZoom*r) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Tvalue,Taylor7c,mul_pow]
    ring
  rw [he,fineRow]
  exact (series_tail h hx (by norm_num [phaseZoom]) 7).trans_lt (by norm_num [phaseZoom])

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathABVandermonde -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

def inverse80 : Fin 7 → Fin 7 → ℤ := ![
  ![0, 0, 0, 80, 0, 0, 0],
  ![-4, 36, -180, 0, 180, -36, 4],
  ![4, -54, 540, -980, 540, -54, 4],
  ![45, -360, 585, 0, -585, 360, -45],
  ![-45, 540, -1755, 2520, -1755, 540, -45],
  ![-81, 324, -405, 0, 405, -324, 81],
  ![81, -486, 1215, -1620, 1215, -486, 81]]
def sample7 (i : Fin 7) : ℝ := ((i.val:ℝ)-3)/3
def inverse7 (i j : Fin 7) : ℝ := (inverse80 i j:ℝ)/80
def poly7 (p : Fin 7 → ℝ) (r : ℝ) : ℝ := ∑ j, p j*r^j.val
def solve7 (y : Fin 7 → ℝ) (i : Fin 7) := ∑ k, inverse7 i k*y k

theorem inverse_all : (∀ i j : Fin 7, (∑ k : Fin 7,
    inverse80 i k*((k.val:ℤ)-3)^j.val) = if i=j then (80:ℤ)*3^j.val else 0) ∧
    (∀ i : Fin 7, (∑ k : Fin 7, |inverse80 i k|) ≤ 80*90) := by
  decide +kernel

theorem sample_radius (i : Fin 7) : |sample7 i| ≤ 1 := by
  have h : (i.val:ℝ) ≤ 6 := by exact_mod_cast (show i.val ≤ 6 by omega)
  rw [sample7,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i.val]

theorem inverse_formula (i j : Fin 7) :
    ∑ k, inverse7 i k*(sample7 k)^j.val = if i=j then 1 else 0 := by
  have h : (∑ k : Fin 7, (inverse80 i k:ℝ)*((k.val:ℝ)-3)^j.val) =
      if i=j then (80:ℝ)*3^j.val else 0 := by exact_mod_cast inverse_all.1 i j
  simp only [inverse7,sample7,div_pow,div_mul_div_comm,←Finset.sum_div,h]
  split
  · exact div_self (by positivity)
  exact zero_div _

theorem inverse_bound (i : Fin 7) : ∑ j, |inverse7 i j| < 150 := by
  have h : ∑ k, |(inverse80 i k:ℝ)| ≤ 80*90 := by exact_mod_cast inverse_all.2 i
  simp only [inverse7,abs_div,abs_of_pos (by norm_num : (0:ℝ)<80),←Finset.sum_div]
  linarith only [h]

theorem retrieve7 (p : Fin 7 → ℝ) : solve7 (fun i => poly7 p (sample7 i)) = p := by
  funext i
  simp only [solve7,poly7,Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ j, p j*(∑ k, inverse7 i k*sample7 k^j.val)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  simp [inverse_formula]

end Wits.Gaussian.V13.FixedPath
end
end

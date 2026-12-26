/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABFineSource
public import WitsBenchmark.V13EndPathYComparison_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

def Gb (i : Fin 13) (j : Fin 48) := phaseCap (fun θ => g430 θ i j)
def Db (k : Fin 12) := phaseCap (fun θ => jump430 θ k)
def paddedWeight (i : Fin 13) (j : Fin 48) :=
  val430 (weight430 pinned i j)+1/10^110
def paddedCut (k : Fin 12) := val430 (source430 (seam pinned k))+1/10^110
def sumG7 := 1.00001*(∑ i, ∑ j, paddedWeight i j*Gb i j^2)+1/10^33
def sumD7 := 1.00001*(∑ k ∈ seamSet true, paddedCut k*Db k^2)+1/10^33

theorem weight7 (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    nodeWeight θ i j ≤ 1.00001*paddedWeight i j := by
  have hh := (abs_le.mp (node_weight_error (θ:=pinned) (by norm_num) i j)).1
  refine (fine_weight ht i j).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [paddedWeight]
  linarith only [hh,eps430_tiny]

theorem cut7 (ht : |θ-pinned| ≤ 0.000000035) (k : Fin 12) :
    sourcePdf (seam θ k) ≤ 1.00001*paddedCut k := by
  have hc : |seam pinned k| ≤ 49.4 := by rw [seam,switch_zero];exact cut_radius _
  have hh := (abs_le.mp (phase_source (hc.trans (by norm_num)))).1
  have hd := fine_pdf hc (phase_switch_motion ht k.succ.castSucc)
  rw [paddedCut]
  unfold seam at *
  linarith only [hh,hd,eps430_tiny,sourcePdf_pos (phaseCut pinned k.succ.castSucc)]

theorem Gbound7 (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48)
    (ha : PhaseDisk (fun t => meshG t i j)) :
    bodyTerm true true θ i j ≤ 1.00001*(paddedWeight i j*Gb i j^2) := by
  have hg : |meshG θ i j| ≤ Gb i j :=
    cap_valid (θ:=θ) (g:=fun t => meshG t i j) ha (w:=fun t => g430 t i j) (fun _ h => (phase_samples_verified h).1 i j) ht
  have hh := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs] at hh
  have hp := (node_positive ht i j).le.trans (weight7 ht i j)
  rw [←mul_assoc]
  exact mul_le_mul (weight7 ht i j) hh (sq_nonneg _) hp

theorem Dbound7 (ht : |θ-pinned| ≤ 0.000000035) (k : Fin 12)
    (ha : PhaseDisk (fun t => costJump true t k)) :
    costTerm true true θ k ≤ 1.00001*(paddedCut k*Db k^2) := by
  have hg : |costJump true θ k| ≤ Db k :=
    cap_valid (θ:=θ) (g:=fun t => costJump true t k) ha (w:=fun t => jump430 t k) (fun _ h => (phase_samples_verified h).2.1 k) ht
  have hh := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs] at hh
  have hp := (sourcePdf_pos _).le.trans (cut7 ht k)
  rw [←mul_assoc]
  exact mul_le_mul (cut7 ht k) hh (sq_nonneg _) hp

end Wits.Gaussian.V13.FixedPath

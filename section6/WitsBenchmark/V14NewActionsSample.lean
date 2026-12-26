/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCleanAlignment
public import WitsBenchmark.V14BridgeInward

@[expose] public section

/-! Section 6.3 and Appendix E.19.  Work with the original source measure,
    without conditioning on the side or on a cell.  Both orientations use the
    same displacement vector.  No symmetry of the compared signal is needed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Central
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option Elab.async false

def published : Fin 6 → ℝ :=
  ![3.294624624,9.963610305,16.872317121,24.168841239,31.97209689,40.371663]
def locationError : Fin 6 → ℝ := ![2e-9,2e-9,2e-9,5e-9,3e-7,0.00012]
def span : Fin 6 → ℝ := ![0.0001,0.0001,0.0001,0.0001,0.01,0.2]
def densityMin : Fin 6 → ℝ := ![0.063,0.0108,0.00026,6.6e-7,1.02e-10,3.95e-16]
def probeError : Fin 6 → ℝ := ![6e-7,1.45e-6,9.2e-6,0.000182,0.00146,0.166]

def mirror (s : Bool) (x : ℝ) := if s then x else -x
def outward (T : ℝ → ℝ) (s : Bool) (x : ℝ) := mirror s (T (mirror s x))
def location (d : Fin 12 → ℝ) (s : Bool) (i : Fin 6) :=
  cut i + mirror s (d (key s i))

variable {d : Fin 12 → ℝ} {T : ℝ → ℝ} {x a b : ℝ}

theorem location_close (hd : narrow d) (s : Bool) (i : Fin 6) :
    |location d s i - cut i| ≤ width i := by
  have h := hd (key s i)
  rw [level_key] at h
  cases s <;> simpa only [location,add_sub_cancel_left,mirror,Bool.false_eq_true,
    if_false,if_true,abs_neg] using h

theorem location_table (hd : narrow d) (s : Bool) (i : Fin 6) :
    |location d s i - published i| < locationError i := by
  apply (abs_sub_le _ (cut i) _).trans_lt
  apply (add_le_add (location_close hd s i) le_rfl).trans_lt
  rw [← lt_sub_iff_add_lt',abs_lt]
  fin_cases i <;> norm_num [abs_div,width,cut,locationError,published,Matrix.cons_val,pc1,pc2,pc3,pc4,pc5,pc6]

theorem location_order (hd : narrow d) (s : Bool) :
    StrictMono (location d s) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have h : published i.castSucc + locationError i.castSucc <
      published i.succ - locationError i.succ := by
    fin_cases i
    · change (3.294624624:ℝ) + 2e-9 < 9.963610305 - 2e-9
      norm_num
    · change (9.963610305:ℝ) + 2e-9 < 16.872317121 - 2e-9
      norm_num
    · change (16.872317121:ℝ) + 2e-9 < 24.168841239 - 5e-9
      norm_num
    · change (24.168841239:ℝ) + 5e-9 < 31.97209689 - 3e-7
      norm_num
    · change (31.97209689:ℝ) + 3e-7 < 40.371663 - 0.00012
      norm_num
  linarith only [h,(abs_lt.mp (location_table hd s i.castSucc)).2,
    (abs_lt.mp (location_table hd s i.succ)).1]

theorem sample_table (i : Fin 6) :
    0 < span i ∧ span i ≤ 0.2 ∧ 0 < probeError i ∧ 0 < densityMin i ∧
    (1.47e-9:ℝ)^2 < span i * (densityMin i * (probeError i)^2) := by
  fin_cases i <;> norm_num [span,probeError,densityMin,Matrix.cons_val]

theorem density_sample (i : Fin 6) (hx : |x| ≤ cut i + width i + span i) :
    densityMin i ≤ dens classical x := by
  have hh : dens classical (cut i + width i + span i) ∈ Icc (densityMin i) 1 := by
    fin_cases i
    · apply density_window 0 0.2171 0.2172 <;>
        norm_num [cut,width,span,densityMin,pc1,Matrix.cons_val,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
    · apply density_window 1 0.9855 0.9856 <;>
        norm_num [cut,width,span,densityMin,pc2,Matrix.cons_val,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
    · apply density_window 5 0.6935 0.6936 <;>
        norm_num [cut,width,span,densityMin,pc3,Matrix.cons_val,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
    · apply density_window 11 0.6827 0.6828 <;>
        norm_num [cut,width,span,densityMin,pc4,Matrix.cons_val,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
    · apply density_window 20 0.4570 0.4571 <;>
        norm_num [cut,width,span,densityMin,pc5,Matrix.cons_val,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
    · apply density_window 32 0.9213 0.9214 <;>
        norm_num [cut,width,span,densityMin,pc6,Matrix.cons_val,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
  exact hh.1.trans (dens_in (hx.trans (le_abs_self _)))

/-- The witness comes from the unconditioned squared error and the exact
    Gaussian density.  Use open intervals so endpoint selections are irrelevant. -/
theorem sample (hc : clean T d) (i : Fin 6) (hlen : b-a = span i)
    (hs : ∀ x ∈ Ioo a b, |x| ≤ cut i + width i + span i ∧ x ∈ mid \ moved (align d)) :
    ∃ x ∈ Ioo a b, |I94 x - T x| < probeError i := by
  obtain ⟨hl,_,he,hd,ht⟩ := sample_table i
  obtain ⟨hi,heq⟩ := Gain.to_density (p:=classical) hc.int
  by_contra! hn
  have hf : IntegrableOn (fun _ => densityMin i * (probeError i)^2) (Ioo a b) :=
    integrableOn_const (ne_of_lt ((by rw [Real.volume_Ioo];finiteness)))
  have hu := setIntegral_mono_on hf hi.integrableOn measurableSet_Ioo (fun x hx => by
    have hh := hs x hx
    rw [offStrip,indicator_of_mem hh.2,firstError]
    exact mul_le_mul (density_sample i hh.1)
      (by simpa only [sq_abs] using pow_le_pow_left₀ he.le (hn x hx) 2)
      (sq_nonneg _) (gaussianPDFReal_nonneg ..))
  have hv := integral_mono_measure (Measure.restrict_le_self (s:=Ioo a b) (μ:=volume))
    (.of_forall fun x => mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)) hi
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo,hlen,max_eq_left hl.le] at hu
  exact (not_le_of_gt ht) (hu.trans (hv.trans (heq.trans_le hc.sq)))

end Wits.Gaussian.V14.Inward.Jumps

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCharges

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

open Low

theorem debit_pair (p q : Side) (w : ℝ) (hz : 0 < z) :
    debit p q w (-z)+debit p q w z = ell p w z+ell q w z := by
  rw [debit,debit,if_neg (by linarith : ¬ 0 ≤ -z),if_pos hz.le,abs_neg,abs_of_pos hz]
  unfold ell sideLoss
  split <;> ring

theorem ell_int (s : Side) (hw : 0 < w) (hc : w ≤ 0.52) :
    IntegrableOn (ell s w) (Ioi 0) noise := by
  apply (charge_nice s s hw hc).int.integrableOn.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [abs_of_pos (mem_Ioi.mp hz)]
  rfl

def budget (s : Side) (w : ℝ) := ∫ z in Ioi 0, ell s w z ∂noise

theorem avg_debit (p q : Side) (hw : 0 < w) (hc : w ≤ 0.52) :
    Avg (debit p q w) (budget p w+budget q w) := by
  have hd := debit_nice p q hw hc
  obtain ⟨hi,he⟩ := reflection hd.1 hd.int
  refine ⟨hd.int,?_⟩
  rw [he,← integral_add hi.integrableOn hd.int.integrableOn,budget,budget,
      ← integral_add (ell_int p hw hc) (ell_int q hw hc)]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ hz => debit_pair p q w (mem_Ioi.mp hz))

end Wits.Gaussian.Local.Scatter

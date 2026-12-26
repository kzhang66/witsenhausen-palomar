/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14Riemann_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Trace Packet
variable {p : Parameters} {T : ℝ → ℝ} {g u z z₀ p₀ A F w r : ℝ}

theorem propagate_right (ht : Trace.pair p T) (ho : Opt (p.k^2) (R (p.fit T)) r u)
    (hg : 0 < g) (hgap : g ≤ u-leftSignal T r) (j : Fin 445) (k : Fin 109)
    {V : ℝ} (hv : R (p.fit T) u ≤ V) (hs : V < traceSum g (weightAt j) k)
    (hz : zTrial k ≤ z) :
    Trace.U p.source (Iic r) T u z < g*weightAt j*Real.exp (-g*(z-zTrial k)) := by
  have ha : p.source (Iic r) ≠ 0 := by
    intro hh
    have h := gaussianReal_absolutelyContinuous' 0 p.Vpos (measure_mono_null Iio_subset_Iic_self hh)
    simp at h
  have hb : p.source (Iic r)ᶜ ≠ 0 := by
    rw [compl_Iic]
    intro hh
    have h := gaussianReal_absolutelyContinuous' 0 p.Vpos hh
    simp at h
  have hx : ∀ᵐ x ∂ProbabilityTheory.cond p.source (Iic r), g ≤ u-T x := by
    have he : ∀ᵐ x ∂p.source, x ≠ r := by simp [ae_iff]
    filter_upwards [ae_cond_mem measurableSet_Iic,he.filter_mono cond_absolutelyContinuous.ae_le]
      with x hxx hne
    linarith only [(switch_order ht ho hgap).1 x (lt_of_le_of_ne hxx hne)]
  rw [show -g*(z-zTrial k) = g*(zTrial k-z) by ring]
  exact (Trace.decay ha hb ht.1.sig hx hg hz).trans_lt
    (mul_lt_mul_of_pos_right (actual_test ht ho hg hgap j k hv hs) (Real.exp_pos _))

theorem minimum_bound {ι : Type} (I : Finset ι) (hne : I.Nonempty)
    (f : ι → ℝ) (x : ℝ) (h : ∀ i ∈ I, x < f i) :
    x < I.inf' hne f := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' hne f
  rw [he]
  exact h i hi

end Wits.Gaussian.V14

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterFrame
public import WitsBenchmark.V14GeoSharp
public import WitsBenchmark.V14GeoMix
public import WitsBenchmark.V14SavingFrontMix

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near
variable {A Q L θ U : ℝ}

theorem crude_mix {P H : ℝ} (hp : 0 < P) (hq : 0 < q)
    (ha : P ≤ A) (hb : q ≤ B) (hl : -d ≤ H) (hu : H ≤ v) :
    harm P q*(v-H)^2 ≤ (v+d)^2 * harm A B := by
  have h1 : harm P q ≤ harm A B := by
    apply le_trans (lower_harm hp hq.le ha)
    rw [show harm A q = harm q A by unfold harm;ring,show harm A B = harm B A by unfold harm;ring]
    exact lower_harm hq (hp.le.trans ha) hb
  rw [mul_comm (harm P q)]
  exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hu) (by linarith) 2)
    h1 (sum_harm hp hq.le).1 (sq_nonneg _)


theorem branch_mix (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hr : a-r ≤ L) (hQ : Q ≤ 5.75) (hi : IncomingData T (R (p.fit T)) r a)
    (ho : Reach T (R (p.fit T)) a q) (hd : RadiusOK a (a-r) d)
    (hy : y ≤ z) (hc : 1.5 ≤ y) (hv : 1.15 ≤ v)
    (hU : envelope p A Q L y ≤ U) (hB : φ (a+v) (a+z) ≤ B) :
    let P := Packet.P p.source (Iic (a+q)) T (a+z)
    let H := Packet.H p.source (Iic (a+q)) T (a+z)
    let θ := v*B/(U+B)
    let F := harm P (φ (a+v) (a+z))*(a+v-H)^2
    F ≤ (v+d)^2*harm U B ∧ (max (2/y) 0.61 ≤ θ → F ≤ v^2*harm U B) := by
  have hw := frame_from ht hi ho
  have h2 : Q ∈ Icc (0:ℝ) 5.75 := ⟨hw.nonneg.trans hq,hQ⟩
  have hu := (prefix_bound ht hp ha hq hr h2 hw hy hc).trans hU
  have hP := (density_data ht (a+q)).2 (a+z)
  have hφ := phi_pos (a+v) (a+z)
  have hl := lower_radius ht hp hi ho hd (hc.trans hy)
  have hh := kept_upper (source_halves p (a+q)).1 ht.1.sig (fun x hx => upper_value hw ho.upper hx) (a+z)
  dsimp only
  constructor
  · rw [show a+v-Packet.H p.source (Iic (a+q)) T (a+z) =
      v-(Packet.H p.source (Iic (a+q)) T (a+z)-a) by ring]
    exact crude_mix hP hφ hu hB hl (by linarith only [hh,hv])
  intro h
  have h3 := (le_max_right _ _).trans h
  have h4 := (div_le_iff₀ (by linarith : 0 < y)).mp ((le_max_left _ _).trans h)
  have ht' := price_bound ht hp ha hq hr h2 hw hy hc h3 h4
  exact sharp_mix hP hφ (hP.trans_le hu) hB rfl
    ((conditional_jensen ht _ _ _).trans (ht'.trans (mul_le_mul_of_nonneg_left hU (sq_nonneg _))))


end Wits.Gaussian.V14.Geo.OuterTrial

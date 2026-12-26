/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main81Regular

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T : ℝ → ℝ} {x y : ℝ}

/-- No jump is allowed strictly between the two evaluation points.
Either endpoint may itself be a jump. -/
theorem span_lt_eight (hc : ClosedCensus p S) (hx : -6.15 ≤ x) (hy : y ≤ 6.15)
    (hn : ∀ z ∈ Ioo x y, ¬ Irremovable p S z) : y-x < 8 := by
  obtain ⟨u,v,l,r,_,hv,hl,_,_,_,hL,hR,hw⟩ := hc
  have outside {z : ℝ} (hz : Irremovable p S z) : z ≤ x ∨ y ≤ z := by
    rcases le_or_gt z x with h|h
    · exact Or.inl h
    exact Or.inr (le_of_not_gt fun h' => hn z ⟨h,h'⟩ hz)
  rcases outside (window_cuts hL).2 with h₁|h₁
  · rcases outside (window_cuts hR).1 with h₂|h₂
    · linarith only [h₂,hy,hl.1]
    rcases hw with ⟨_,hs⟩|⟨q,_,ha,hb,hj,_⟩
    · linarith only [h₁,h₂,hs.2]
    have hi : Irremovable p S q := fun V he => (hj V he).1
    rcases outside hi with h|h
    · linarith only [h,h₂,hb.2]
    linarith only [h,h₁,ha.2]
  linarith only [h₁,hx,hv.2]

theorem trace_secant (ht : T ∈ p.canonical) (hxy : x < y)
    (hg : ∀ z ∈ Ioo x y, Gentle T z) :
    0 < leftSignal T y - T x ∧ leftSignal T y - T x < 0.042*(y-x) := by
  let F := fun t => if t = y then leftSignal T y else T t
  have ey : F y = leftSignal T y := if_pos rfl
  have ex : F x = T x := if_neg hxy.ne
  have eq {z : ℝ} (hz : z < y) : T =ᶠ[𝓝 z] F := by
    filter_upwards [gt_mem_nhds hz] with t ht'
    exact (if_neg (show t ≠ y from (show t < y from ht').ne)).symm
  have hc : ContinuousOn F (Icc x y) := by
    intro z hz
    rcases hz.2.eq_or_lt with e|hlt
    · subst z
      have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
      have h : ContinuousWithinAt F (Iio y) y := by
        unfold ContinuousWithinAt
        rw [ey]
        apply (show Tendsto T (𝓝[<] y) (𝓝 (leftSignal T y)) from hm.tendsto_nhdsLT y).congr'
        filter_upwards [self_mem_nhdsWithin] with t ht'
        exact (if_neg (show t ≠ y from (show t < y from ht').ne)).symm
      exact (continuousWithinAt_Iio_iff_Iic.mp h).mono (fun _ hh => hh.2)
    rcases hz.1.eq_or_lt with e|hgt
    · subst z
      have h : ContinuousWithinAt T (Ioi x) x := ht.2.2 x
      have h' : ContinuousWithinAt T (Icc x y) x :=
        (continuousWithinAt_Ioi_iff_Ici.mp h).mono (fun _ hh => hh.1)
      unfold ContinuousWithinAt at *
      rw [ex]
      exact h'.congr' ((eq hxy).filter_mono nhdsWithin_le_nhds)
    exact ((hg z ⟨hgt,hlt⟩).1.congr (eq hlt)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope F (deriv T) hxy hc
    (fun z hz => (hg z hz).1.differentiableAt.hasDerivAt.congr_of_eventuallyEq (eq hz.2).symm)
  have hd := (hg z hz).2
  rw [he,ex,ey] at hd
  exact ⟨(div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp hd.1,
    (div_lt_iff₀ (sub_pos.mpr hxy)).mp hd.2⟩

end Wits.Gaussian.V14.Staircase.Central77

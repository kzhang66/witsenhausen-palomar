/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP103Essential
public import Wits.Bridge

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase
open Parameters Reference Trace
set_option maxHeartbeats 2200000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T S h : ℝ → ℝ} {r l u : ℝ}

/-- A version-invariant property. Artificial spikes on a null set do not count. -/
def Irremovable (p : Parameters) (S : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ V : ℝ → ℝ, V =ᵐ[p.source] S → ¬ ContinuousAt V r

/-- Both limits are ordinary one-sided limits of a common representative. -/
def SideLimits (p : Parameters) (S : ℝ → ℝ) (r l u : ℝ) : Prop :=
  ∃ V : ℝ → ℝ, V =ᵐ[p.source] S ∧ Tendsto V (𝓝[<] r) (𝓝 l) ∧
    Tendsto V (𝓝[>] r) (𝓝 u)

theorem side_limits_iff (ht : T ∈ p.canonical) (he : S =ᵐ[p.source] T) :
    SideLimits p S r l u ↔ l = leftSignal T r ∧ u = T r := by
  have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
  have hl : Tendsto T (𝓝[<] r) (𝓝 (leftSignal T r)) := hm.tendsto_nhdsLT r
  constructor
  · rintro ⟨V,hv,h1,h2⟩
    have hd := hv.trans he
    refine ⟨tendsto_nhds_unique_of_frequently_eq h1 hl ?_,
      tendsto_nhds_unique_of_frequently_eq h2 (ht.2.2 r) (p.freq_right hd r)⟩
    intro hz
    obtain ⟨a,ha,hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hz
    have h0 : p.source (Ioo a r) = 0 := measure_mono_null hsub (ae_iff.mp hd)
    have hh := gaussianReal_absolutelyContinuous' 0 p.Vpos h0
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hh
    exact not_le_of_gt (sub_pos.mpr (show a < r from ha)) hh
  rintro ⟨rfl,rfl⟩
  exact ⟨T,he.symm,hl,ht.2.2 r⟩

theorem irremovable_iff (ht : T ∈ p.canonical) (he : S =ᵐ[p.source] T) :
    Irremovable p S r ↔ leftSignal T r < T r := by
  constructor
  · intro hi
    have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
    have hx : leftSignal T r ≤ T r := csSup_le (nonempty_Iio.image T)
      (by rintro _ ⟨x,hx,rfl⟩; exact hm (le_of_lt hx))
    refine hx.lt_of_ne fun h => hi T he.symm ?_
    have hl : Tendsto T (𝓝[<] r) (𝓝 (leftSignal T r)) := hm.tendsto_nhdsLT r
    rw [h] at hl
    exact continuousAt_iff_continuous_left_right.mpr
      ⟨continuousWithinAt_Iio_iff_Iic.mp hl,continuousWithinAt_Ioi_iff_Ici.mp (ht.2.2 r)⟩
  intro h V hv hc
  exact h.ne' (Remote.contact_at_continuity ht (hv.trans he) hc)

theorem extreme_choices (ht : T ∈ p.canonical) (r : ℝ) :
    IsLeast {v | Opt (p.k^2) (R (p.fit T)) r v} (leftSignal T r) ∧
    IsGreatest {v | Opt (p.k^2) (R (p.fit T)) r v} (T r) := by
  obtain ⟨s,hs,rfl⟩ := p.canonical_stream ht
  rw [(p.in_canonical hs).2]
  have h1 := least_trace p.Kpos (p.decoded_smooth s).1.continuous
    (fun z => (p.signal_last s z).1) r
  have h2 := p.signal_last s r
  exact ⟨⟨h1.1,fun _ hv => h1.2 _ hv⟩,⟨h2.1,fun _ hv => h2.2 _ hv⟩⟩

theorem intrinsic_tie_iff (ht : T ∈ p.canonical) (he : S =ᵐ[p.source] T) :
    Irremovable p S r ↔ ∃ v w : ℝ, v < w ∧
      Opt (p.k^2) (R (p.fit T)) r v ∧ Opt (p.k^2) (R (p.fit T)) r w := by
  obtain ⟨hl,hu⟩ := extreme_choices ht r
  rw [irremovable_iff ht he]
  constructor
  · exact fun h => ⟨_,_,h,hl.1,hu.1⟩
  rintro ⟨_,_,h,hv,hw⟩
  exact lt_of_le_of_lt (hl.2 hv) (h.trans_le (hu.2 hw))

/-- Pointwise characterization on the entire real line, before any numerical
    localization. The limits determine the size even for non-monotone versions. -/
theorem optimal_switch_set (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum) :
    ∃ T ∈ classical.canonical, S =ᵐ[classical.source] T ∧ ∀ x : ℝ,
      (∀ a b, SideLimits classical S x a b ↔ a = leftSignal T x ∧ b = T x) ∧
      (Irremovable classical S x ↔ leftSignal T x < T x) ∧
      (Irremovable classical S x ↔ ∃ v w : ℝ, v < w ∧
        Opt 0.04 (R (classical.fit T)) x v ∧ Opt 0.04 (R (classical.fit T)) x w) ∧
      (∀ g : ℝ, 0 ≤ g → g < T x - leftSignal T x →
        ∀ V : ℝ → ℝ, V =ᵐ[classical.source] S → EssentialJump V x g) := by
  obtain ⟨w,hw,he⟩ := classical.exact_optimal_rep ha ho
  have ht := (classical.in_canonical hw).1
  refine ⟨_,ht,he.1,fun x => ⟨fun _ _ => side_limits_iff ht he.1,
    irremovable_iff ht he.1,?_,fun _ hg hj _ hv =>
      transfer_jump ht (hv.trans he.1) hg hj⟩⟩
  rw [← show classical.k^2 = 0.04 by norm_num [classical]]
  exact intrinsic_tie_iff ht he.1
end Wits.Gaussian.V14.Staircase

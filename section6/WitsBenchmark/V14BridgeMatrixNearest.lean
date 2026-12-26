/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatrixReflect
public import Wits.SharpContact
public import Wits.BoxConclusions

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.MatrixProof
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000
variable {θ a t x y z : ℝ} {v : Fin 14 → ℝ}
open Trace Gain Reference Remote
variable {T U : ℝ → ℝ}

/-- Using a canonical representative is essential at the jumps. -/
theorem reflected_value (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] U) (x : ℝ) :
    U x = -leftSignal T (-x) := by
  have hn : Tendsto (fun y : ℝ => -y) (𝓝[>] x) (𝓝[<] (-x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_neg.tendsto x).mono_left nhdsWithin_le_nhds,?_⟩
    exact eventually_mem_nhdsWithin.mono fun y hy => neg_lt_neg (show x < y from hy)
  have hl : Tendsto T (𝓝[<] (-x)) (𝓝 (leftSignal T (-x))) :=
    (mono_choice classical.Kpos (canonical_policy ht).opt).tendsto_nhdsLT _
  have hf : Tendsto (flipLaw T) (𝓝[>] x) (𝓝 (-leftSignal T (-x))) := (hl.comp hn).neg
  apply tendsto_nhds_unique_of_frequently_eq (hu.2.2 x) hf
  intro hbad
  obtain ⟨z,hz,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hbad
  have hm : classical.source (Ioo x z) = 0 := measure_mono_null hs (ae_iff.mp he.symm)
  have hv := gaussianReal_absolutelyContinuous' 0 classical.Vpos hm
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hv
  exact not_le_of_gt (sub_pos.mpr (show x < z from hz)) hv

theorem unflip_ae (he : flipLaw T =ᵐ[classical.source] U) :
    T =ᵐ[classical.source] flipLaw U := by
  have hh := flip_ae he
  rwa [flip_flip] at hh

theorem reflected_left (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] U) (x : ℝ) :
    leftSignal U x = -T (-x) := by
  rw [reflected_value hu ht (unflip_ae he).symm,neg_neg,neg_neg]

theorem jump_reflect (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] U) (x : ℝ) :
    x ∈ jumps U ↔ -x ∈ jumps T := by
  change leftSignal U x < U x ↔ _
  rw [reflected_left ht hu he,reflected_value ht hu he,neg_lt_neg_iff]
  rfl

def nearest (T : ℝ → ℝ) (r : ℝ) := r ∈ jumps T ∧ ∀ x ∈ jumps T, |r| ≤ |x|

theorem nearest_exists (ht : T ∈ classical.canonical) :
    ∃ r, nearest T r ∧ |r| < 5.4 := by
  obtain ⟨x,hx,hj⟩ := TableBound.center_switch ht (by norm_num [classical])
    (by norm_num [classical]) (by norm_num [classical]) (by norm_num [classical])
  have ha : |x| < 5.4 := abs_lt.mpr hx
  let c : jumps T := ⟨x,show leftSignal T x < T x by linarith only [hj]⟩
  obtain ⟨C,hC⟩ := Sharp.compact_jumps ht 5.4
  obtain ⟨r,_,hr⟩ := C.exists_min_image (fun d => |d.1|) ⟨c,hC c ha.le⟩
  have hs : |r.1| < 5.4 := (hr c (hC c ha.le)).trans_lt ha
  refine ⟨r.1,⟨r.2,?_⟩,hs⟩
  intro z hz
  rcases le_or_gt |z| 5.4 with hl|hl
  · exact hr ⟨z,hz⟩ (hC ⟨z,hz⟩ hl)
  exact hs.le.trans hl.le

def oriented (T : ℝ → ℝ) (r : ℝ) := nearest T r ∧ 0 ≤ r ∧ r < 5.4

theorem choose_side (ht : T ∈ classical.canonical) :
    ∃ U ∈ classical.canonical,
      (T =ᵐ[classical.source] U ∨ T =ᵐ[classical.source] flipLaw U) ∧
      ∃ r, oriented U r := by
  obtain ⟨x,⟨hx,hm⟩,hh⟩ := nearest_exists ht
  rcases le_or_gt 0 x with h|h
  · exact ⟨T,ht,.inl .rfl,x,⟨hx,hm⟩,h,(le_abs_self _).trans_lt hh⟩
  obtain ⟨U,hu,he⟩ := reflect_rep ht
  refine ⟨U,hu,.inr (unflip_ae he),-x,⟨?_,?_⟩,(neg_pos.mpr h).le,(neg_le_abs x).trans_lt hh⟩
  · rwa [jump_reflect ht hu he,neg_neg]
  intro y hy
  simpa only [abs_neg] using hm (-y) ((jump_reflect ht hu he y).mp hy)
end Wits.Gaussian.V14.MatrixProof

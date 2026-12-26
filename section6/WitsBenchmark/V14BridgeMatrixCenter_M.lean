/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14BridgeMatrixBranch

@[expose] public section

/-! ### V14BridgeMatrixCenter -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}
open Trace Gain MatrixProof
/-- A coarse bound suffices. The integer inequalities use the full [-.75,.75]
    polynomial argument domain. -/
theorem outer_nominal (hθ : |θ-pinned| ≤ 0.00026) (k : Bool) :
    25.3 < outgoing k θ := by
  have ht := small_argument (θ:=θ) (hθ.trans (by norm_num))
  cases k
  · have hh : Outer.lower Outer.phaseB 7500 253000
        (Outer.minus [] ((Outer.Local13.cells 2).headD [])) = true := by decide +kernel
    have hl := Outer.lower13 ht hh
    rw [show Outer.curve [] (Outer.Local13.argument θ) = 0 by rfl,zero_sub] at hl
    exact lt_of_eq_of_lt (by norm_num : (25.3:ℝ)=(253000:ℤ)/((10000:ℝ))) hl
  have hh : Outer.lower Outer.phaseB 7500 253000
      (Outer.minus ((Outer.Local13.cells 10).headD []) []) = true := by decide +kernel
  have hl := Outer.lower13 ht hh
  rw [show Outer.curve [] (Outer.Local13.argument θ) = 0 by rfl,sub_zero] at hl
  exact lt_of_eq_of_lt (by norm_num : (25.3:ℝ)=(253000:ℤ)/((10000:ℝ))) hl

variable {f g : ℝ → ℝ} {s r A : ℝ}

theorem mean_le_end (hr : s < r) (hg : Outer.Branch g s r) :
    Outer.intervalMean classical g s r ≤ g r := by
  have hw : ∀ᵐ x ∂classical.source.restrict (Ioc s r), g x ≤ g r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact sub_nonneg.mp (hg.difference hx.1.le le_rfl hx.2).1
  have hh := integral_mono_ae (hg.integrable classical) (integrable_const (g r)) hw
  rw [setIntegral_const,smul_eq_mul,mul_comm] at hh
  exact (div_le_iff₀ (Outer.interval_mass_pos classical hr)).mpr hh

theorem mean_ge_start (hr : s < r) (hg : Outer.Branch g s r) :
    g s ≤ Outer.intervalMean classical g s r := by
  apply Outer.mean_lower hr (hg.integrable classical)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact sub_nonneg.mp (hg.difference le_rfl hx.2 hx.1.le).1

theorem center_exists (ha : a < s) (hs : s ∈ Icc (31.90:ℝ) 32.04)
    (hr : r ∈ Ioc (39.93:ℝ) 40.81) (hf : Outer.Branch f a s) (hg : Outer.Branch g s r)
    (hn : ∀ x ∈ Ioo a s, |f x-A| ≤ 0.57) (hA : 25.3 < A)
    (hd : Outer.retainedLower s ≤ Outer.intervalMean classical g s r -
      Outer.intervalMean classical f a s)
    (hu : Outer.intervalMean classical g s r-s ≤ 4.15) :
    ∃ x ∈ Ioo s r, g x = x := by
  have hl : A-0.57 ≤ Outer.intervalMean classical f a s := by
    apply Outer.mean_lower ha (hf.integrable classical)
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    linarith only [(abs_le.mp (hn x hx)).1]
  have he : Outer.retainedLower s = 7.85 := by
    rw [Outer.retainedLower,if_neg (by linarith only [hs.1]),if_neg (by linarith only [hs.1])]
  rw [he] at hd
  have hsr : s < r := by linarith only [hs.2,hr.1]
  have hv := (hg.difference le_rfl le_rfl hsr.le).2
  have h₀ : 0 < g s-s := by
    linarith only [mean_le_end hsr hg,hs.1,hs.2,hr.2,hl,hv,hA,hd]
  have h₁ : g r-r < 0 := by
    linarith only [mean_ge_start hsr hg,hs.2,hr.1,hu,hv]
  obtain ⟨x,hx,heq⟩ := intermediate_value_Icc' hsr.le
    (hg.continuous.sub continuousOn_id) (show (0:ℝ) ∈ Icc (g r-r) (g s-s) from ⟨h₁.le,h₀.le⟩)
  change g x-x = 0 at heq
  refine ⟨x,⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,sub_eq_zero.mp heq⟩
  · rintro rfl;exact h₀.ne' heq
  · rintro rfl;exact h₁.ne heq
end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/-! ### V14BridgeMatrixOuter -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}
open Trace Gain MatrixProof
theorem next_reflected (ht : T ∈ classical.canonical) (hn : Next T a b) :
    Next (sideLaw false T) (-b) (-a) := by
  obtain ⟨hh,he⟩ := side_valid ht false
  refine ⟨neg_lt_neg hn.1,?_⟩
  intro z hz hj
  exact hn.2 (-z) ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
    ((jump_reflect ht hh he z).mp hj)

theorem grid_out (ht : T ∈ classical.canonical) (θ : ℝ) (s : Bool) :
    Next (sideLaw s T) (fourth s (grid ht θ)) (previous s (grid ht θ)) ∧
    Next (sideLaw s T) (previous s (grid ht θ)) (position s (grid ht θ)) := by
  cases s
  · exact ⟨next_reflected ht (consecutive ht θ 2 (by decide) (by decide)),
      next_reflected ht (consecutive ht θ 1 (by decide) (by decide))⟩
  exact ⟨consecutive ht θ 10 (by decide) (by decide),
    consecutive ht θ 11 (by decide) (by decide)⟩

theorem fourth_low (hθ : |θ-pinned| ≤ 0.00026) (hm : Moved c (refcut θ)) (s : Bool) :
    23.87 ≤ fourth s c := by
  have hc : Cuts c :=
    (Outer.Local13.family (small_argument (hθ.trans (by norm_num)))).cuts c hm
  cases s
  · have hh := (hc 3).2
    rw [show top 3 = -23870 by decide,Outer.Rows.coord] at hh
    change 23.87 ≤ -c 3
    norm_num at hh
    linarith only [hh]
  have hh := (hc 10).1
  rw [show bottom 10 = 23870 by decide,Outer.Rows.coord] at hh
  change 23.87 ≤ c 10
  norm_num at hh
  linarith only [hh]

theorem grid_regular (ht : T ∈ classical.canonical) (i : Fin 13) (hl : 1 ≤ i.val)
    (hu : i.val ≤ 11) (hc : stableOn T (grid ht θ i.castSucc) (grid ht θ i.succ)) :
    Outer.Branch (pieceAt T (grid ht θ i.succ)) (grid ht θ i.castSucc) (grid ht θ i.succ) :=
  piece_branch ht (consecutive ht θ i hl hu) hc

theorem strip_from_endpoints (ht : T ∈ classical.canonical)
    {A : ℝ} (hl : A-0.57 ≤ T a) (hu : leftSignal T b ≤ A+0.57)
    (x : ℝ) (hx : x ∈ Ioo a b) : |T x-A| ≤ 0.57 := by
  have hh : T a ≤ T x ∧ T x ≤ leftSignal T b := trace_range ht hx
  rw [abs_le]
  constructor <;> linarith only [hl,hu,hh.1,hh.2]

def rayEnd (T : ℝ → ℝ) (c : Fin 14 → ℝ) (s : Bool) :=
  sideLaw s T (position s c)

theorem outgoing_optimal (ht : T ∈ classical.canonical) (c : Fin 14 → ℝ) (s : Bool) :
    Opt (classical.k^2) (R (orient s (classical.fit T))) (position s c) (rayEnd T c s) := by
  rw [←side_fit ht s]
  exact (Remote.canonical_policy (side_valid ht s).1).opt _
end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

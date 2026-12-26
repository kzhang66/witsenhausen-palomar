/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP49Real_T
public import WitsBenchmark.V14OuterRankRead
public import Mathlib.Tactic.FinCases

@[expose] public section

section
/-! One retained E.17 row controls four comparisons on each side.
The row is evaluated at physical interval means, prior to any cost bound. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ a s r : ℝ}

/-- The nominal fifth cell is controlled by the original polynomials. -/
theorem outgoing_window (hθ : |θ-pinned| ≤ 0.00026) (k : Bool) :
    outgoing k θ ∈ Icc (27.86:ℝ) 28.08 := by
  have h := small_argument (θ:=θ) (hθ.trans (by norm_num))
  have hz : Outer.curve [] (Outer.Local13.argument θ) = 0 := rfl
  cases k
  · have hl := Outer.lower13 (C:=[]) (D:=Outer.Local13.constant 2) (m:=278600) h (by decide +kernel)
    have hu := Outer.lower13 (C:=Outer.Local13.constant 2) (D:=[]) (m:=-280800) h (by decide +kernel)
    norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at hl hu
    change -Outer.curve (Outer.Local13.constant 2) (Outer.Local13.argument θ) ∈ _
    constructor <;> linarith only [hl,hu]
  have hl := Outer.lower13 (C:=Outer.Local13.constant 10) (D:=[]) (m:=278600) h (by decide +kernel)
  have hu := Outer.lower13 (C:=[]) (D:=Outer.Local13.constant 10) (m:=-280800) h (by decide +kernel)
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at hl hu
  change Outer.curve (Outer.Local13.constant 10) (Outer.Local13.argument θ) ∈ _
  constructor <;> linarith only [hl,hu]








end Wits.Gaussian.V14.InnerPaper.Near

end
end

section
/-! One retained E.17 row controls four comparisons on each side.
The row is evaluated at physical interval means, prior to any cost bound. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ o a b c d : ℝ}


structure Windows (a b c d : ℝ) : Prop where
  first : a ∈ Icc (3.29:ℝ) 3.46
  second : b ∈ Icc (9.79:ℝ) 10.13
  third : c ∈ Icc (16.70:ℝ) 17.04
  fourth : d ∈ Icc (24:ℝ) 24.34

theorem physical_mean (ht : T ∈ classical.canonical) (hn : Next T a b)
    (hs : stableOn T a b) :
    T a ≤ Outer.intervalMean classical T a b ∧
    Outer.intervalMean classical T a b ≤ leftSignal T b ∧
    leftSignal T b - T a ≤ 0.042*(b-a) ∧
    (0 < a → Outer.intervalMean classical T a b ≤ T a + 0.042*(25/a)) := by
  have hb := piece_branch ht hn hs
  rw [←piece_mean T a b,←piece_inner (T:=T) hn.1,←piece_right T b]
  refine ⟨?_,?_,(hb.difference le_rfl le_rfl hn.1.le).2,?_⟩
  · apply Outer.mean_lower hn.1 (hb.integrable _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact sub_nonneg.mp (hb.difference le_rfl hx.2 hx.1.le).1
  · have hw : ∀ᵐ x ∂classical.source.restrict (Ioc a b),
        pieceAt T b x ≤ pieceAt T b b := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact sub_nonneg.mp (hb.difference hx.1.le le_rfl hx.2).1
    have hh := integral_mono_ae (hb.integrable classical) (integrable_const (pieceAt T b b)) hw
    rw [setIntegral_const,smul_eq_mul,mul_comm] at hh
    exact (div_le_iff₀ (Outer.interval_mass_pos classical hn.1)).mpr hh
  intro ha
  apply Outer.mean_upper rfl ha hn.1 (hb.integrable _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact sub_le_iff_le_add'.mp (hb.difference le_rfl hx.2 hx.1.le).2



end Wits.Gaussian.V14.InnerPaper.Near

end
end

section
/-! One retained E.17 row controls four comparisons on each side.
The row is evaluated at physical interval means, prior to any cost bound. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {v : Fin 14 → ℝ}



theorem inner_centers (hθ : |θ-pinned| ≤ 0.00026) :
    fixedCenter θ 3 ∈ Icc (-20.40:ℝ) (-20.38) ∧
    fixedCenter θ 4 ∈ Icc (-13.33:ℝ) (-13.30) ∧
    fixedCenter θ 5 ∈ Icc (-6.59:ℝ) (-6.55) ∧
    fixedCenter θ 6 ∈ Icc (-0.03:ℝ) 0.03 ∧
    fixedCenter θ 7 ∈ Icc (6.55:ℝ) 6.59 ∧
    fixedCenter θ 8 ∈ Icc (13.30:ℝ) 13.33 ∧
    fixedCenter θ 9 ∈ Icc (20.38:ℝ) 20.40 := by
  have h := small_argument (θ:=θ) (hθ.trans (by norm_num))
  have hz : Outer.curve [] (Outer.Local13.argument θ) = 0 := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have hl := Outer.lower13 (C:=Outer.Local13.constant 3) (D:=[]) (m:=-204000) h (by decide +kernel)
    have hu := Outer.lower13 (C:=[]) (D:=Outer.Local13.constant 3) (m:=203800) h (by decide +kernel)
    norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at hl hu
    change Outer.curve (Outer.Local13.constant 3) (Outer.Local13.argument θ) ∈ _
    constructor <;> linarith only [hl,hu]
  · have hl := Outer.lower13 (C:=Outer.Local13.constant 4) (D:=[]) (m:=-133300) h (by decide +kernel)
    have hu := Outer.lower13 (C:=[]) (D:=Outer.Local13.constant 4) (m:=133000) h (by decide +kernel)
    norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at hl hu
    change Outer.curve (Outer.Local13.constant 4) (Outer.Local13.argument θ) ∈ _
    constructor <;> linarith only [hl,hu]
  · have hl := Outer.lower13 (C:=Outer.Local13.constant 5) (D:=[]) (m:=-65900) h (by decide +kernel)
    have hu := Outer.lower13 (C:=[]) (D:=Outer.Local13.constant 5) (m:=65500) h (by decide +kernel)
    norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at hl hu
    change Outer.curve (Outer.Local13.constant 5) (Outer.Local13.argument θ) ∈ _
    constructor <;> linarith only [hl,hu]
  · have hl := Outer.lower13 (C:=Outer.Local13.constant 6) (D:=[]) (m:=-300) h (by decide +kernel)
    have hu := Outer.lower13 (C:=[]) (D:=Outer.Local13.constant 6) (m:=-300) h (by decide +kernel)
    norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at hl hu
    change Outer.curve (Outer.Local13.constant 6) (Outer.Local13.argument θ) ∈ _
    constructor <;> linarith only [hl,hu]
  · have hl := Outer.lower13 (C:=Outer.Local13.constant 7) (D:=[]) (m:=65500) h (by decide +kernel)
    have hu := Outer.lower13 (C:=[]) (D:=Outer.Local13.constant 7) (m:=-65900) h (by decide +kernel)
    norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at hl hu
    change Outer.curve (Outer.Local13.constant 7) (Outer.Local13.argument θ) ∈ _
    constructor <;> linarith only [hl,hu]
  · have hl := Outer.lower13 (C:=Outer.Local13.constant 8) (D:=[]) (m:=133000) h (by decide +kernel)
    have hu := Outer.lower13 (C:=[]) (D:=Outer.Local13.constant 8) (m:=-133300) h (by decide +kernel)
    norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at hl hu
    change Outer.curve (Outer.Local13.constant 8) (Outer.Local13.argument θ) ∈ _
    constructor <;> linarith only [hl,hu]
  · have hl := Outer.lower13 (C:=Outer.Local13.constant 9) (D:=[]) (m:=203800) h (by decide +kernel)
    have hu := Outer.lower13 (C:=[]) (D:=Outer.Local13.constant 9) (m:=-204000) h (by decide +kernel)
    norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at hl hu
    change Outer.curve (Outer.Local13.constant 9) (Outer.Local13.argument θ) ∈ _
    constructor <;> linarith only [hl,hu]
end Wits.Gaussian.V14.InnerPaper.Near

end
end

section
/-! One retained E.17 row controls four comparisons on each side.
The row is evaluated at physical interval means, prior to any cost bound. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false




end Wits.Gaussian.V14.InnerPaper.Near

end
end

noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference Remote Trace Gain Inward Inward.Reach Inward.Reach.Joint
open V13.FixedPath Link MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option autoImplicit false
set_option Elab.async false
end Wits.Gaussian.V14.InnerPaper.Near
end

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatchMass
public import WitsBenchmark.V14BridgeMatchControl
public import WitsBenchmark.V14BridgeBoundData

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Parameters
set_option maxRecDepth 26000
set_option maxHeartbeats 7600000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
namespace Match
open InlineTransfer Central Real Outer.Local13 Outer.Rows
open InlineTransfer.Envelope
variable {w : ℝ} {i : Bool}

theorem root5 (i : Bool) : rad i / sqrt 1.05e-10 ≤ 0.0000042 := by
  have hl : 1.024e-5 ≤ sqrt 1.05e-10 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  cases i <;> norm_num [rad] at hl ⊢ <;> linarith only [hl]

theorem root6 (i : Bool) :
    rad i / sqrt 5.55e-16 ≤ if i then (0.0001386:ℝ) else 0.001816 := by
  have hl : 2.355e-8 ≤ sqrt 5.55e-16 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  cases i <;> norm_num [rad] at hl ⊢ <;> linarith only [hl]

theorem cut_norm {F R : ℝ} {ι : Type} [Fintype ι] {f v : ι → ℝ} {d : ℝ}
    (hf : ∀ j, 0 < f j) (hF : 0 < F) (j : ι) (hj : F ≤ f j)
    (hs : (∑ t, f t * v t^2) ≤ d^2) (hb : Fine.size d w ≤ R) :
    |v j| ≤ R / sqrt F := by
  have hh := (Finset.single_le_sum (f:=fun t => f t * v t^2)
    (fun t _ => mul_nonneg (hf t).le (sq_nonneg _)) (Finset.mem_univ j)).trans hs
  rw [le_div_iff₀ (Real.sqrt_pos.2 hF)]
  apply le_trans _ hb
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,sq_abs,Real.sq_sqrt hF.le]
  linarith only [hh,mul_le_mul_of_nonneg_right hj (sq_nonneg (v j)),sq_nonneg w]

theorem switch_range (hθ : |θ-phase| ≤ 3.45e-8)
    (hr : Fine.size (V classical θ c) w ≤ rad i) (s : Bool) :
    |c (cutIndex 4 s)| ∈ Icc lo5 hi5 ∧ |c (cutIndex 5 s)| ∈ Icc (lo6 i) (hi6 i) := by
  have hh {j : Fin 6} {F : ℝ} (hF : 0 < F) (hd : F ≤ dens classical (pinnedCut j s θ))
      (he : ∃ z, cutIndex j s = free z) :
      |c (cutIndex j s)-pinnedCut j s θ| ≤ rad i / sqrt F := by
    obtain ⟨z,hz⟩ := he
    change F ≤ dens classical (refcut θ (cutIndex j s)) at hd
    change |c (cutIndex j s)-refcut θ (cutIndex j s)| ≤ _
    rw [hz] at hd ⊢
    exact cut_norm (LiftCost.free_floor (θ:=θ)) hF z hd (Lift13.squared classical θ c).symm.le hr
  have hd (j : Fin 6) (z : ℝ) :
      |(|z| - anchorCut j)| ≤ |z-pinnedCut j s θ|+5.1e-8 := by
    rw [←signed_abs j s]
    exact (abs_abs_sub_abs_le _ _).trans
      ((abs_sub_le z (pinnedCut j s θ) (signedCut j s)).trans
        (add_le_add le_rfl (nominal_distance hθ j s)))
  have h₁ := (hd 4 (c (cutIndex 4 s))).trans
    (add_le_add ((hh (by norm_num) (nominal_floors hθ s).1.le
      (by cases s <;> decide +kernel)).trans (root5 i)) le_rfl)
  have h₂ := (hd 5 (c (cutIndex 5 s))).trans
    (add_le_add ((hh (by norm_num) (nominal_floors hθ s).2
      (by cases s <;> decide +kernel)).trans (root6 i)) le_rfl)
  rw [cut_eq,abs_le] at h₁ h₂
  have hu : cutNat 4 = 31972096890738547893227906874440850 := by decide +kernel
  have hv : cutNat 5 = 40371663110923566403157801297064190 := by decide +kernel
  rw [hu] at h₁
  rw [hv] at h₂
  cases i <;> norm_num [lo5,hi5,lo6,hi6,mem_Icc] at h₁ h₂ ⊢ <;>
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem ranges (hm : Moved c (refcut θ)) (hθ : |θ-phase| ≤ 3.45e-8)
    (hr : Fine.size (V classical θ c) w ≤ rad i) :
    (c 11 ∈ Icc lo5 hi5 ∧ c 12 ∈ Icc (lo6 i) (hi6 i)) ∧
    (-c 2 ∈ Icc lo5 hi5 ∧ -c 1 ∈ Icc (lo6 i) (hi6 i)) := by
  have ha : |c 2| ∈ Icc lo5 hi5 ∧ |c 1| ∈ Icc (lo6 i) (hi6 i) := switch_range hθ hr false
  have hb : |c 11| ∈ Icc lo5 hi5 ∧ |c 12| ∈ Icc (lo6 i) (hi6 i) := switch_range hθ hr true
  have hp := (Outer.Local13.family (small_argument (hθ.trans (by norm_num)))).cuts _ hm
  have h₁ : c 1 ≤ 0 := (hp 1).2.trans (by
    rw [show top 1 = -39760 by decide +kernel];norm_num [coord])
  have h₂ : c 2 ≤ 0 := (hp 2).2.trans (by
    rw [show top 2 = -31470 by decide +kernel];norm_num [coord])
  have h₃ : 0 ≤ c 11 := le_trans (by
    rw [show bottom 11 = 31470 by decide +kernel];norm_num [coord]) (hp 11).1
  have h₄ : 0 ≤ c 12 := le_trans (by
    rw [show bottom 12 = 39760 by decide +kernel];norm_num [coord]) (hp 12).1
  rw [abs_of_nonpos h₁,abs_of_nonpos h₂] at ha
  rw [abs_of_nonneg h₃,abs_of_nonneg h₄] at hb
  exact ⟨hb,ha⟩

end Match
end Wits.Gaussian.V14.Inward.Reach.Joint

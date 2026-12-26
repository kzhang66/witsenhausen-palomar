/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeActionGeometry
public import WitsBenchmark.V14BridgeCellIndex

@[expose] public section

/- v14 Theorem 6.1. Entry points for the action implication, the price
   implication and a version of the theorem with hypotheses. The version
   without them is in `WitsBenchmark/Final.lean`. -/
open MeasureTheory Set Filter
noncomputable section
namespace Wits.Gaussian.V14.Inward
open Parameters Reference Arc Remote Allocation TwoPass SplitTotals
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
variable {θ : ℝ} {v : Fin 14 → ℝ} {T S h : ℝ → ℝ}

def radius (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) :=
    Fine.size (Vcost θ (Arc.interior v)) (Wcost T θ (Arc.interior v) (label θ v))

/-- An action estimate, independent of all cost and quadrature certificates.
    The two hypotheses besides optimality are the phase and central radius. -/
theorem actions_of_radius (ht : T ∈ classical.canonical)
    (hθ : |θ-pinned| < 9.685e-10) (hs : radius T θ v ≤ 2.344e-12) :
    rms classical.source (firstError T) < 1.29e-4 ∧
    rms Reference.law (secondError T (classical.fit T)) < 1.32e-4 ∧
    rms Reference.law (obsDiff (classical.fit T)) < 1.34e-7 ∧
    classical.cost I94 (classical.fit T)-classical.optimum ≤ 1.79e-14 :=
  (actions_of_geometry ht (label_correct hθ.le v) (index_meas _ _ _) hθ hs).2.2

def debit (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) :=
  inside classical TwoPass.D T - Fine.sharp |θ-pinned|
    (Vcost θ (Arc.interior v)) (Wcost T θ (Arc.interior v) (label θ v))

/-- Open analytic tests for a particular optimizer. The central test refers
    to the restricted objective, not to the global optimum. -/
structure Tests (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) : Prop where
  central : benchmark - debit T θ v < 4.32112013e-23
  exterior1 : radius T θ v ≤ 4.276e-11 → comparisons T row1
  exterior2 : radius T θ v ≤ 3.263e-12 → comparisons T row2

theorem tests_from_core {j : ℝ} (hr : benchmark-j < 4.32112013e-23)
    (hc : j + Fine.sharp |θ-pinned| (Vcost θ (Arc.interior v))
      (Wcost T θ (Arc.interior v) (label θ v)) ≤ inside classical TwoPass.D T)
    (h₁ : radius T θ v ≤ 4.276e-11 → comparisons T row1)
    (h₂ : radius T θ v ≤ 3.263e-12 → comparisons T row2) : Tests T θ v := by
  refine ⟨?_,h₁,h₂⟩
  unfold debit
  linarith only [hr,hc]

theorem from_tests (ht : T ∈ classical.canonical) (hc : Tests T θ v) :
    4.32e-55 ≤ benchmark-classical.optimum ∧ benchmark-classical.optimum < 9.8006734e-26 ∧
    |θ-pinned| < 9.685e-10 ∧ radius T θ v ≤ 2.344e-12 ∧ conclusion T := by
  let V := Vcost θ (Arc.interior v)
  let W := Wcost T θ (Arc.interior v) (label θ v)
  have h₀ := (discard ht.1 mass_D measurableSet_Icc).trans_eq ht.2.1
  have he (b : ℝ) (h : twoSides classical TwoPass.D T b) :
      2*b ≤ classical.optimum-inside classical TwoPass.D T := by
    rw [← ht.2.1]
    exact physical ht.1 mass_D measurableSet_Icc h
  have h₁ (hr : Fine.size V W ≤ 4.276e-11) :
      2*2.1503250588e-23 ≤ classical.optimum-inside classical TwoPass.D T := by
    apply he
    rw [show (2.1503250588e-23:ℝ) = (↑(21503250588:ℕ):ℝ)/10^33 by norm_num]
    exact price_from_bins (hc.exterior1 hr) bound1
  have h₂ (hr : Fine.size V W ≤ 3.263e-12) :
      2*2.1557988283e-23 ≤ classical.optimum-inside classical TwoPass.D T := by
    apply he
    rw [show (2.1557988283e-23:ℝ) = (↑(21557988283:ℕ):ℝ)/10^33 by norm_num]
    exact price_from_bins (hc.exterior2 hr) bound2
  have hs : debit T θ v + Fine.sharp |θ-pinned| V W ≤ inside classical TwoPass.D T :=
    (sub_add_cancel _ _).le
  obtain ⟨hu,ha,hv⟩ := TwoPass.close (sub_pos.mp eq_6_4_left).le hs hc.central h₀ h₁ h₂
  rw [abs_abs] at ha
  exact ⟨TailPair.eq_6_4_left_explicit,hu,ha,hv,actions_of_radius ht ha (v:=v) hv⟩

/-- A single witness suffices for the value. This implication says nothing
    about the actions of other optimal signals. -/
theorem price_of_one (hi : ReferenceInterval benchmark) (ht : T ∈ classical.canonical)
    (hc : Tests T θ v) : FineInterval classical.optimum := by
  have hu := (from_tests ht hc).2.1
  exact fine_cost hi eq_6_4_left (by linarith only [hu])

/-- A hypothesis of the theorems below. Different optimizers may have different
    witnesses and may need different orientations. -/
def AllTests :=
  ∀ U ∈ classical.canonical, ∃ T ∈ classical.canonical,
    (U =ᵐ[classical.source] T ∨ U =ᵐ[classical.source] flipLaw T) ∧
    ∃ θ v, Tests T θ v

theorem all_signals (hw : AllTests)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    (4.32e-55 ≤ benchmark-classical.optimum ∧ benchmark-classical.optimum < 9.8006734e-26) ∧
    conclusion S := by
  obtain ⟨r,hr,_⟩ := classical.exact_optimal_rep hs hp
  obtain ⟨T,ht,_,θ,v,hc⟩ := hw _ (classical.in_canonical hr).1
  obtain ⟨hl,hu,_⟩ := from_tests ht hc
  refine ⟨⟨hl,hu⟩,Orient.lift_optimal ?_ hs hp⟩
  intro U hU
  obtain ⟨A,hA,he,φ,w,hc'⟩ := hw U hU
  exact ⟨A,hA,he,(from_tests hA hc').2.2.2.2⟩

/-- The exact printed conclusion, assuming AllTests. `WitsBenchmark/Final.lean`
    proves it without this assumption.
    The reference interval is an additional input only for the decimals. -/
theorem theorem61 (hi : ReferenceInterval benchmark) (hw : AllTests)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    0 < benchmark - classical.optimum ∧ benchmark - classical.optimum < 9.82e-26 ∧
    rms classical.source (fun x => (I94 x-x)-(S x-x)) < 1.3e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) -
        classical.fit S (S w.1+w.2)) < 1.7e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) -
        classical.fit S (I94 w.1+w.2)) < 1.34e-7 ∧
    0.166922310095540647682618169 < classical.optimum ∧
    classical.optimum < 0.166922310095540647682618269 := by
  obtain ⟨⟨_,h₂⟩,h₄,h₅,h₆,_⟩ := all_signals hw hs hp
  have h₃ := fine_cost hi eq_6_4_left (by linarith only [h₂])
  simp only [sub_sub_sub_cancel_right]
  refine ⟨eq_6_4_left,h₂.trans (by norm_num),h₄.trans (by norm_num),?_,?_,h₃⟩
  · unfold rms secondError at h₅
    simp only [rms,executed,recv,Parameters.fit] at h₅ ⊢
    apply lt_trans _ (by norm_num : (1.32e-4:ℝ) < 1.7e-4)
    simpa only [sub_sq_comm] using h₅
  · unfold rms obsDiff at h₆
    simp only [rms,executed,recv,Parameters.fit] at h₆ ⊢
    simpa only [sub_sq_comm] using h₆

end Wits.Gaussian.V14.Inward

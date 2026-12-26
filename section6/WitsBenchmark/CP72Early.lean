/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP71FirstPrice
public import WitsBenchmark.PracPocketPopulation

@[expose] public section

-- V14RankEarly.lean
section
/-! The first two fields of FiniteRanges, with the original numerical
constants. The first exterior case needs only Exterior and Regular. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Initial
open Parameters Reference Remote Trace Gain MatrixProof Local Local.Low Adjacent Packet PacketEstimate
set_option maxRecDepth 50000
set_option maxHeartbeats 9500000
set_option Elab.async false
set_option autoImplicit false
variable {S : ℝ → ℝ} {a b c d ℓ r t x : ℝ}

theorem price_data (ht : S ∈ classical.canonical)
    (hl : Junction (R (classical.fit S)) c a ℓ)
    (hu : r ≤ b) (hq : r-a ∈ Ioo (2.15:ℝ) 4.15)
    (hr : ∀ z ∈ Icc a b, Tie (R (classical.fit S)) z ↔ z=r)
    (ho : ∀ z ∈ Icc a r, BranchData (R (classical.fit S)) a z)
    (hs : Regular (R (classical.fit S)) a ℓ r) (hx : x ∈ Icc ℓ r) :
    let u := inverseBranch (R (classical.fit S)) a x
    R (classical.fit S) u ≤ 0.19 ∧
    (∀ᵐ t ∂classical.source, t ∈ Ioc ℓ r → |S t-u| ≤ 0.35) ∧
    (∀ᵐ t ∂classical.source, t ∉ Ioc ℓ r → t ∉ Ioi r → S t ≤ u) := by
  let f := inverseBranch (R (classical.fit S)) a
  have ha : a ∈ Icc ℓ r := ⟨by linarith only [hl.right.1],by linarith only [hq.1]⟩
  have hq' (v : ℝ) (hv : v ∈ Icc ℓ r) : Opt 0.04 (R (classical.fit S)) v (f v) := by
    rcases le_total v a with hh|hh
    · exact (hl.higher v ⟨hv.1,hh⟩).1
    exact (ho v ⟨hh,hv.2⟩).1
  have hf : Outer.Branch f ℓ r := by
    refine ⟨fun v hv => (hs v hv).1.continuousAt.continuousWithinAt,?_⟩
    intro v hv
    have hi := hs v (Ioo_subset_Icc_self hv)
    exact ⟨hi.1.differentiableAt,hi.2.2.2.1.le,hi.2.2.2.2.le⟩
  have hd (z : ℝ) (hz : z ∈ Ioo ℓ r) :
      HasDerivAt (R (classical.fit S)) (0.08*(z-f z)) (f z) := by
    have hi := ((actual ht).diff (f z)).hasDerivAt
    have he' := Wits.stationary (hq' z (Ioo_subset_Icc_self hz)) hi
    convert hi using 1
    linarith only [he']
  have hb := row_integral (arc_motion hf) hf.continuous (actual ht).diff.continuous
    (fun z hz => (hf.derivs z hz).1) hd (fun z hz => (hf.derivs z hz).2) ha
    (center_value ht hl.pair.2.1) hx
  have hv : |x-a| ≤ 4.15 := abs_le.mpr
    ⟨by linarith only [hx.1,hl.right.2],by linarith only [hx.2,hq.2]⟩
  have he : ∀ᵐ t ∂classical.source, t ≠ r ∧ t ≠ ℓ := by
    filter_upwards [show ∀ᵐ t ∂classical.source, t ≠ r by simp [ae_iff],
      show ∀ᵐ t ∂classical.source, t ≠ ℓ by simp [ae_iff]] with t h h' using ⟨h,h'⟩
  refine ⟨((center_risks hb).1 hl.close.2.1 hv).le.trans (by norm_num),?_,?_⟩
  · filter_upwards [he] with t h
    intro hh
    rw [←packet_eq ht hl hu hr ho (show t ∈ Ioo ℓ r from ⟨hh.1,lt_of_le_of_ne hh.2 h.1⟩)]
    have h₁ := abs_lt.mp (hs t ⟨hh.1.le,hh.2⟩).2.1
    have h₂ := abs_lt.mp (hs x hx).2.1
    exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.2],by linarith only [h₁.2,h₂.1]⟩
  filter_upwards [he] with t h
  intro hn hn'
  have hl' := lt_of_le_of_ne (show t ≤ ℓ from le_of_not_gt fun h' =>
    hn ⟨h',le_of_not_gt hn'⟩) h.2
  have ht' : Opt 0.04 (R (classical.fit S)) t (S t) := by
    rw [←show classical.k^2=0.04 by norm_num [classical]]
    exact (canonical_policy ht).opt t
  exact Wits.ordered (by norm_num) (hl'.trans_le hx.1) ht' (hq' x hx)

theorem central (ht : S ∈ classical.canonical)
    (hw : |a| ≤ 4) (hl : Junction (R (classical.fit S)) c a ℓ)
    (hr : Junction (R (classical.fit S)) a b r)
    (hs : Regular (R (classical.fit S)) a ℓ r) :
    HalfAtMost (classical.fit S) (inverseBranch (R (classical.fit S)) a) ℓ r 1.667 := by
  intro x hx
  obtain ⟨hv,h₁,_⟩ := price_data ht hl hr.cut.2
    (show r-a ∈ Ioo (2.15:ℝ) 4.15 from
      ⟨by linarith only [hr.left.1],by linarith only [hr.left.2]⟩)
    hr.unique hr.lower hs hx
  have hh : 0.285 < classical.source.real (Ioc ℓ r) :=
    (Local.Scatter.Narrow.centered (p:=classical) rfl hw
      (show ℓ ≤ a-2.5 by linarith only [hl.right.1])
      (show a+2.5 ≤ r by linarith only [hr.left.1])).trans_le
        (measureReal_mono Ioo_subset_Ioc_self)
  have hn : classical.source.real (Ioc ℓ r)ᶜ ≤ T 2600*classical.source.real (Ioc ℓ r) := by
    have hh' : classical.source.real (Ioc ℓ r)ᶜ+classical.source.real (Ioc ℓ r) ≤ 1 := by
      rw [←measureReal_union disjoint_compl_left measurableSet_Ioc]
      exact measureReal_le_one
    rw [show T 2600 = 2.6 by norm_num [T]]
    linarith only [hh,hh']
  refine central_bound ht hv (actual_paired ht measurableSet_Ioc h₁
    (by norm_num [T]) hn (by norm_num [T]) hn measurableSet_Ioc.compl disjoint_compl_right ?_ hv)
  filter_upwards with t ht₁ ht₂
  exact (ht₂ ht₁).elim

theorem first (ht : S ∈ classical.canonical)
    (hl : Junction (R (classical.fit S)) c a ℓ)
    (hr : Geo.Exterior (R (classical.fit S)) S a b r)
    (hs : Regular (R (classical.fit S)) a ℓ r) :
    HalfAtMost (classical.fit S) (inverseBranch (R (classical.fit S)) a) ℓ r 1.703 := by
  intro x hx
  obtain ⟨hv,h₁,h₂⟩ := price_data ht hl (by linarith only [hr.distance.2,hr.spacing.1])
    hr.distance hr.unique hr.outgoing hs hx
  have hm := first_mass (p:=classical) rfl
    (show a ∈ Icc (4:ℝ) 11.4 from ⟨hr.start.1.le,by linarith only [hr.start.2]⟩)
    hl.right.1.le hr.distance.1.le
  have hn := first_ratio (p:=classical) rfl hr.start.1.le hl.right.1.le hr.distance.1.le
  rw [sub_sub_cancel,show a+(r-a)=r by ring] at hm hn
  have hM : classical.source.real (Ioc ℓ r)ᶜ ≤ T 30000*classical.source.real (Ioc ℓ r) :=
    measureReal_le_one.trans (by rw [show T 30000 = 30 by norm_num [T]];linarith only [hm])
  have hN : classical.source.real (Ioi r) ≤ T 405*classical.source.real (Ioc ℓ r) := by
    rw [show T 405 = 0.405 by norm_num [T]]
    exact ((div_lt_iff₀ (lt_trans (by norm_num) hm)).mp hn).le
  exact first_bound ht hv (actual_paired ht measurableSet_Ioc h₁
    (by norm_num [T]) hM (by norm_num [T]) hN measurableSet_Ioi
    (disjoint_left.mpr fun _ h h' => (not_lt_of_ge h.2) h') h₂ hv)

end Wits.Gaussian.V14.Inward.Reach.Joint.Initial

end
end

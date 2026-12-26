/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.JoinSharpRoute_S
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

/-! Jumps, strips and slopes of every canonical optimum from `PriorGeometryAndRows`.
The first part (strict 1.459e-9 bound, reversal and `StripData`) is the text of V14NewActionsSwitch.lean, which cannot be
imported beside CP48Prior because of repeated names; here it lives in its own namespace. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Printed
open Wits.Gaussian.V14.Inward
section
open ClassicalBounds ClassicalBounds.Strips Central Reference Arc
set_option maxHeartbeats 6200000
set_option maxRecDepth 17000
set_option Elab.async false
variable {θ : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ} {l : ℝ → Fin 13} {x W : ℝ}

/- Retain quantitative slack from V14BridgeBranchBudget.lean so that
   the strict inequality in main.tex line 743 follows without changing
   the meaning of the weak inequalities in Bound. -/
private theorem off_1459 {d : Fin 12 → ℝ} {g : ℝ → ℝ} (ht : T ∈ classical.canonical) (hd : narrow d)
    (hg : Bound classical.source g (5.8e-11))
    (he : ∀ᵐ x ∂classical.source, x ∈ mid \ moved (align d) →
        |I94 x-T x| ≤ |g x| + (1.4e-9) + farCharge x) :
    Bound classical.source (offStrip T (align d)) 1.459e-9 := by
  have hg' : Bound classical.source (fun x => |g x|) (5.8e-11) :=
    ⟨hg.meas.abs,by simpa only [sq_abs] using hg.int,by simpa only [sq_abs] using hg.sq⟩
  have hc : Bound classical.source (fun _ => (1.4e-9:ℝ)) (1.4e-9) :=
    ⟨measurable_const,integrable_const _,by simp [Measure.real]⟩
  have hb := ((hg'.add hc (by norm_num) (by norm_num)).add far_bound (by norm_num) (by norm_num))
  have hf : Measurable (offStrip T (align d)) :=
    (reference_meas.sub ht.1.sig).indicator (mid_meas.diff (covers hd).moved_meas)
  have hi : ∀ᵐ x ∂classical.source, (offStrip T (align d) x)^2 ≤
      (|g x| + (1.4e-9) + farCharge x)^2 := by
    filter_upwards [he] with x hx
    by_cases h : x ∈ mid \ moved (align d)
    · rw [offStrip,indicator_of_mem h,firstError,←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx h) 2
    rw [offStrip,indicator_of_notMem h,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  have hint : Integrable (fun x => offStrip T (align d) x ^ 2) classical.source := by
    apply hb.int.mono' (hf.pow_const _).aestronglyMeasurable
    filter_upwards [hi] with x hx
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact ⟨hf,hint,(integral_mono_ae hint hb.int hi).trans (hb.sq.trans (by norm_num))⟩

theorem strict_aligned (ht : T ∈ classical.canonical) (hl : labelsOk θ v l)
    (hm : Measurable l) (hp : polyCheck θ v l)
    (hθ : |θ-pinned| < 9.685e-10)
    (hs : Fine.size (Vcost θ v) (Wcost T θ v l) ≤ 2.344e-12) :
    Bound classical.source (offStrip T (align (offset θ v))) 1.459e-9 := by
  have hθ' := hθ.le.trans (by norm_num : (9.685e-10:ℝ) ≤ 1.02e-9)
  have hd := narrow_for_phase hθ' hs
  have hq := integrated_lift hθ' hs hl hm
  obtain ⟨ha,hi⟩ := residual_regular ht θ v hm
  have hw : Bound classical.source (residualD T θ v l) 2.344e-12 := by
    refine ⟨ha,hi,?_⟩
    have he : Wcost T θ v l ^ 2 = ∫ x, residualD T θ v l x ^ 2 ∂classical.source :=
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    rw [← he]
    exact (le_add_of_nonneg_left (sq_nonneg (Vcost θ v))).trans (Real.sqrt_le_iff.mp hs).2
  have hg := (hw.add hq (by norm_num) (by norm_num)).weaken
    (b:=5.8e-11) (by norm_num) (by norm_num)
  apply off_1459 ht hd hg
  filter_upwards [hp] with x hx
  intro h
  rw [residualD,adjustment,indicator_of_mem h.1,indicator_of_mem h.1,raised,
    sub_add_eq_sub_sub,sub_add_cancel,abs_sub_comm (T x)]
  linarith only [abs_sub_le (I94 x) (realSignal θ (l x) x) (T x),hx h]

end

open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Central
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
set_option Elab.async false
variable {d : Fin 12 → ℝ} {S T U h : ℝ → ℝ} {θ x : ℝ} {z : Fin 14 → ℝ}

theorem precise_rev (hd : Arc.precise d) : Arc.precise (reversed d) := by
  intro k
  rw [reversed,abs_neg]
  have h := hd (key (!side k) (level k))
  rwa [level_key] at h

theorem band_rev (d : Fin 12 → ℝ) (s : Bool) (i : Fin 6) (x : ℝ) :
    x ∈ band (reversed d) (key s i) ↔ -x ∈ band d (key (!s) i) := by
  have he : reversed d (key s i) = -d (key (!s) i) := by
    rw [reversed,side_key,level_key]
  have hh : center (key s i) = -center (key (!s) i) := by
    cases s <;> simp [Strips.center,side_key,level_key]
  rw [band,band,hh,he,←neg_add,mem_Ioo,mem_Ioo,min_lt_iff,lt_max_iff,min_lt_iff,lt_max_iff,and_comm]
  apply and_congr <;> apply or_congr <;> constructor <;> intro h <;> linarith only [h]

theorem moved_rev (hd : Arc.precise d) (x : ℝ) :
    x ∈ moved (align (reversed d)) ↔ -x ∈ moved (align d) := by
  rw [Arc.bands (precise_rev hd),Arc.bands hd,mem_iUnion,mem_iUnion]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨key (!side k) (level k),(band_rev d (side k) (level k) x).mp (by rwa [key_round])⟩
  rintro ⟨k,hk⟩
  exact ⟨key (!side k) (level k),(band_rev d (!side k) (level k) x).mpr
    (by rwa [Bool.not_not,key_round])⟩

theorem rms_rev (ht : T ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] U) (hd : Arc.precise d) :
    rms classical.source (offStrip U (align (reversed d))) =
      rms classical.source (offStrip T (align d)) := by
  have hm : Measurable (offStrip T (align d)) :=
    (reference_meas.sub ht.1.sig).indicator (mid_meas.diff (covers hd.narrower).moved_meas)
  have ho : flipLaw I94 = I94 := Orient.mirrors _ _
  unfold rms
  congr 1
  refine Eq.trans ?_ (reflect_int _ (hm.pow_const 2))
  apply integral_congr_ae
  filter_upwards [he] with x hx
  have hv : x ∈ mid ↔ -x ∈ mid := by simp [mid,ClassicalBounds.outside]
  have hh : x ∈ mid \ moved (align (reversed d)) ↔ -x ∈ mid \ moved (align d) := by
    rw [mem_diff,mem_diff,hv,moved_rev hd]
  by_cases h : x ∈ mid \ moved (align (reversed d))
  · have hi : -I94 (-x) = I94 x := congrFun ho x
    change -T (-x) = U x at hx
    rw [offStrip,offStrip,indicator_of_mem h,indicator_of_mem (hh.mp h),firstError,firstError,
      ←hi,←hx]
    ring
  rw [offStrip,offStrip,indicator_of_notMem h,indicator_of_notMem (mt hh.mpr h)]

def StripData (T : ℝ → ℝ) (d : Fin 12 → ℝ) : Prop :=
  Arc.precise d ∧ classical.source.real (⋃ k, band d k) < 1.57e-10 ∧
  rms classical.source (offStrip T (align d)) < 1.47e-9

theorem strip_data (hd : Arc.precise d)
    (he : rms classical.source (offStrip T (align d)) < 1.47e-9) : StripData T d := by
  have hm := (Arc.short_budgets hd).1
  rw [Arc.bands hd] at hm
  exact ⟨hd,hm.trans (by norm_num),he⟩

theorem strip_of_radius (ht : T ∈ classical.canonical) (b : Box θ z)
    (hθ : |θ-Arc.pinned| < 9.685e-10) (hr : radius T θ z ≤ 2.344e-12) :
    StripData T (Arc.offset θ z) := by
  have hm := b.interior_eq
  have hl := Arc.label_correct hθ.le z
  have hp := Arc.physical_match hθ.le hr hl
  have hd := Arc.reduced_for_phase hθ.le (v:=Arc.interior z)
    (W:=Arc.Wcost T θ (Arc.interior z) (Arc.label θ z)) hr
  have hb := (strict_aligned ht hl (Arc.index_meas _ _ _) hp hθ hr).sq
  rw [hm] at hd hb
  have hs : rms classical.source (offStrip T (align (Arc.offset θ z))) < 1.47e-9 :=
    (Real.sqrt_lt' (by norm_num)).mpr (hb.trans_lt (by norm_num))
  exact strip_data hd hs

theorem StripData.transfer (hd : StripData U d) (he : S =ᵐ[classical.source] U) :
    classical.source.real (⋃ k, band d k) < 1.57e-10 ∧
    rms classical.source ((mid \ ⋃ k, band d k).indicator (fun x => I94 x - S x)) < 1.47e-9 := by
  refine ⟨hd.2.1,Eq.trans_lt ?_ hd.2.2⟩
  rw [offStrip,Arc.bands hd.1]
  unfold rms
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with x hx
  by_cases hm : x ∈ mid \ ⋃ k, band d k
  · rw [indicator_of_mem hm,indicator_of_mem hm,firstError,hx]
  rw [indicator_of_notMem hm,indicator_of_notMem hm]



/-! ### Slopes on the inner cells and next to the sixth switch -/

/-- A signal has derivative bounded by `C` off the twelve switches of `d` on `(-b, b)`. -/
def SlopeOff (T : ℝ → ℝ) (d : Fin 12 → ℝ) (C : ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Ioo a b, (∀ s i, x ≠ signedCut d s i) → DifferentiableAt ℝ T x ∧ |deriv T x| ≤ C

/-- The slope bound of Proposition tie6:slopes on all thirteen minus two cells. -/
theorem inner_slopes (hh : Slopes T θ z) :
    SlopeOff T (Arc.offset θ z) 0.042 (signedCut (Arc.offset θ z) false 5)
      (signedCut (Arc.offset θ z) true 5) := by
  intro x hx hn
  rw [signed_exact,signed_exact] at hx
  change x ∈ Ioo (V13.FixedPath.displaced θ z 1) (V13.FixedPath.displaced θ z 12) at hx
  have hne (j : Fin 14) (h₁ : j ≠ 0) (h₂ : j ≠ 13) : x ≠ V13.FixedPath.displaced θ z j := by
    obtain ⟨k,hk⟩ := Arc.inner_rank j h₁ h₂
    have h := hn (side k) (level k)
    rwa [signed_exact,key_round,←hk] at h
  by_contra hbad
  have hs (n : ℕ) (h : n < 12) : V13.FixedPath.displaced θ z ⟨n+1,by omega⟩ < x := by
    induction n with
    | zero => exact hx.1
    | succ n ih =>
      let i : Fin 13 := ⟨n+1,by omega⟩
      have hi : Reach.Inner i := by
        constructor
        · intro e
          have he := congrArg Fin.val e
          change n+1=0 at he
          omega
        · intro e
          have he := congrArg Fin.val e
          change n+1=12 at he
          omega
      have hl : lo θ z i < x := ih (by omega)
      have hu : x ≠ Reach.hi θ z i := by
        apply hne i.succ
        · intro e
          have he := congrArg Fin.val e
          change n+1+1=0 at he
          omega
        · intro e
          have he := congrArg Fin.val e
          change n+1+1=13 at he
          omega
      change Reach.hi θ z i < x
      apply lt_of_not_ge
      intro hx'
      exact hbad (hh i hi x ⟨hl,lt_of_le_of_ne hx' hu⟩)
  exact (hs 11 (by decide)).not_gt hx.2

/-- Slope bounds on an open set pass to the canonical version of the reflected signal. -/
theorem flip_slopes (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] U) {G : Set ℝ} (hG : IsOpen G) {P : ℝ → Prop}
    (h : ∀ y ∈ G, DifferentiableAt ℝ T y ∧ P (deriv T y)) (hx : -x ∈ G) :
    DifferentiableAt ℝ U x ∧ P (deriv U x) := by
  have hc : ∀ y, -y ∈ G → U y = -T (-y) := by
    intro y hy
    rw [reflected_value ht hu he,
      ← Remote.contact_at_continuity ht (EventuallyEq.rfl : T =ᵐ[classical.source] T)
        (h (-y) hy).1.continuousAt]
  have hn : ∀ᶠ y in 𝓝 x, -y ∈ G := (continuous_neg.tendsto x).eventually (hG.mem_nhds hx)
  have hd : HasDerivAt (fun y => -T (-y)) (-(deriv T (-x) * (-1))) x :=
    ((h (-x) hx).1.hasDerivAt.comp x (hasDerivAt_id' x).neg).neg
  have hd' : HasDerivAt U (-(deriv T (-x) * (-1))) x :=
    hd.congr_of_eventuallyEq (hn.mono fun y hy => hc y hy)
  refine ⟨hd'.differentiableAt,?_⟩
  rw [hd'.deriv,mul_neg_one,neg_neg]
  exact (h (-x) hx).2

theorem neg_signed (d : Fin 12 → ℝ) (s : Bool) (i : Fin 6) :
    signedCut (reversed d) s i = -signedCut d (!s) i := by
  rw [signedCut,signedCut,location_rev]
  cases s <;> simp [mirror]

theorem isOpen_off (d : Fin 12 → ℝ) (a b : ℝ) :
    IsOpen {y : ℝ | y ∈ Ioo a b ∧ ∀ s i, y ≠ signedCut d s i} := by
  have hf : (Set.range fun q : Bool × Fin 6 => signedCut d q.1 q.2).Finite := Set.finite_range _
  have he : {y : ℝ | y ∈ Ioo a b ∧ ∀ s i, y ≠ signedCut d s i} =
      Ioo a b ∩ (Set.range fun q : Bool × Fin 6 => signedCut d q.1 q.2)ᶜ := by
    ext y
    simp only [mem_setOf_eq,mem_inter_iff,mem_compl_iff,mem_range,Prod.exists,not_exists,
      and_congr_right_iff]
    exact fun _ => ⟨fun h s i he => h s i he.symm,fun h s i he => h s i he.symm⟩
  rw [he]
  exact isOpen_Ioo.inter hf.isClosed.isOpen_compl

theorem SlopeOff.rev (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] U) {C a b : ℝ} (h : SlopeOff T d C a b) :
    SlopeOff U (reversed d) C (-b) (-a) := by
  intro x hx hn
  refine flip_slopes (P:=fun r => |r| ≤ C) ht hu he (isOpen_off d a b)
    (fun y hy => h y hy.1 hy.2) ⟨⟨by linarith only [hx.2],by linarith only [hx.1]⟩,?_⟩
  intro s i hh
  have := hn (!s) i
  rw [neg_signed,Bool.not_not] at this
  exact this (by linarith only [hh])

end Wits.Gaussian.V14.Inward.Jumps.Printed

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWCP48BandResult
public import WitsBenchmark.CP48Later
public import WitsBenchmark.CP48Prior_T

@[expose] public section

-- V14NewActionsEdges 8cd073f1e62e5b1f621801b8bd526a5347c89e50c9c7ace25c8ea0adae56f10e
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false

/-- Three untilted price rows close the two gaps surrounding the two
    original band tables, with endpoints scaled by 2000. -/
theorem side_low : rows 105260 510 0 9408000000 0 2 = true := by decide +kernel
theorem side_high : rows 108300 200 0 9408000000 0 1 = true := by decide +kernel

end Wits.Gaussian.V14.EndBand

end

-- V14NewActionsPacket 64caa672315768c91ddbb92daebf34ec075d63f8dbe3a6d661091eb8b855e232
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Packet
open Remote Reference Parameters Adjacent Reach
open Reach.Joint.Window Reach.Joint.Window.EndpointGrid Reach.Joint.Window.EndpointGrid.NoiseMesh
set_option maxHeartbeats 17000000
set_option maxRecDepth 50000
set_option Elab.async false
variable {T : ℝ → ℝ} {l u v x y b z D d L A B p X t a μ h c : ℝ}

/- The following projection, trace and gap calculations are extracted
   from V14FifteenTrace/ Fraction/ Cells/ Exit. The new range starts at
   52.63. In particular x-44.618 ≥ 8 and x-44.618-5.8 ≥ 2.2 hold on it.
   V14NewBandSpec provides the actual definitions of the band bills. -/
theorem right_mass (ht : T ∈ classical.canonical) (r : ℝ) :
    0 < (classical.source.map T).real (Ici (T r)) := by
  have hmono := mono_choice classical.Kpos (Remote.canonical_policy ht).opt
  apply lt_of_lt_of_le (Outer.Q_pos classical r)
  unfold Outer.Q Measure.real
  rw [Measure.map_apply ht.1.sig measurableSet_Ici]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun x hx =>
    show T r ≤ T x from hmono (le_of_lt hx)))

theorem signal_gap (ht : T ∈ classical.canonical) {r f : ℝ} (hf : 0 ≤ f)
    (hs : f ≤ traceAverage (classical.source.map T) (T r) (-b)) (hb : b < 0) (hz : z ≤ b) :
    traceFloor f (-b) ≤ max (T r-classical.fit T (T r+z)) 0 := by
  letI : IsProbabilityMeasure (classical.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hm : Monotone (classical.fit T) := post_mono _
  have hl := trace_point (neg_pos.mpr hb) (right_mass ht r)
  rw [sub_neg_eq_add] at hl
  exact ((traceFloor_mono hf hs (neg_pos.mpr hb) le_rfl).trans hl).trans
    (max_le_max (sub_le_sub le_rfl (hm (add_le_add le_rfl hz))) le_rfl)

theorem leastTilt_posPart (hl : 0 ≤ l) (hb : b ≤ 0) (hz : z ≤ b) (hD : D ≤ max x 0) :
    leastTilt l b D ≤ (1-l*z)*x^2-2*l*x := by
  have ha : 0 < 1-l*b := by linarith only [mul_nonpos_of_nonneg_of_nonpos hl hb]
  have hr : 0 ≤ l*(b-z)*x^2 :=
    mul_nonneg (mul_nonneg hl (sub_nonneg.mpr hz)) (sq_nonneg _)
  unfold leastTilt
  dsimp only
  rcases le_or_gt D (l/(1-l*b)) with h|h
  · rw [max_eq_right h]
    set t := l/(1-l*b)
    have h₁ : t*(1-l*b) = l := div_mul_cancel₀ l ha.ne'
    have h₂ := mul_nonneg ha.le (sq_nonneg (x-t))
    linarith only [hr,h₂,congrArg (fun w => (x-t)*w) h₁]
  have hd := lt_of_le_of_lt (div_nonneg hl ha.le) h
  have hDx : D ≤ x := by
    rcases le_max_iff.mp hD with h'|h'
    · exact h'
    exact (not_le_of_gt hd h').elim
  rw [max_eq_left h.le]
  have h₁ : l ≤ D*(1-l*b) := (div_le_iff₀ ha).mp h.le
  have h₂ := mul_nonneg ha.le (sq_nonneg (x-D))
  have h₃ := mul_nonneg (sub_nonneg.mpr hDx) (sub_nonneg.mpr h₁)
  linarith only [hr,h₂,h₃]

def signalF (L A B X : ℝ) := X*(L*A-B)/(1+X*A)

theorem floorF_nonneg (hd : 8 ≤ d) (hp : 0 ≤ p) : 0 ≤ floorF d p := by
  have h : 0 ≤ d-0.601 := by linarith
  unfold floorF fraction
  exact le_min (by positivity) (by positivity)

theorem interpolate (hp : 0 ≤ p) (ha : A ∈ Icc (1:ℝ) 1.26) :
    floorF d p * (1+p*A) ≤ p*((d-0.601)*A+0.595) := by
  have hl : floorF d p ≤ fraction d p 1 := min_le_left _ _
  have hu : floorF d p ≤ fraction d p 1.26 := min_le_right _ _
  have hl' := (le_div_iff₀ (by positivity : 0 < 1+p*1)).mp hl
  have hu' := (le_div_iff₀ (by positivity : 0 < 1+p*1.26)).mp hu
  rcases le_total (floorF d p) (d-0.601) with h|h
  · linarith only [hl',mul_nonneg hp (mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr h))]
  linarith only [hu',mul_nonneg hp (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr h))]

theorem floorF_le (hd : 8 ≤ d) (hL : d ≤ L) (ha : A ∈ Icc (1:ℝ) 1.26)
    (hb : B ≤ 0.006+0.601*(A-1)) (hp : 0 < p) (hx : p ≤ X) :
    floorF d p ≤ signalF L A B X := by
  have ha0 := le_trans (by norm_num : (0:ℝ) ≤ 1) ha.1
  have hx0 := hp.trans_le hx
  have ht := floorF_nonneg hd hp.le
  have h : floorF d p ≤ p*(L*A-B-floorF d p*A) := by
    linarith only [interpolate (d:=d) hp.le ha,
      mul_le_mul_of_nonneg_left hb hp.le,
      mul_nonneg hp.le (mul_nonneg (sub_nonneg.mpr hL) ha0)]
  have hz := nonneg_of_mul_nonneg_right (ht.trans h) hp
  have hg := h.trans (mul_le_mul_of_nonneg_right hx hz)
  unfold signalF
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [hg]

theorem mass_le {R : ℝ} (hr : 13290000 ≤ R) (hy : v ≤ y)
    (hμ : 44.599 ≤ μ) (hw : 2.2 ≤ v-μ+b) (hb : b ≤ 0) (hz : z ≤ b) :
    cellMass y b ≤ R * Real.exp (-(v-μ)*(z+(v-μ)/2)) := by
  have h₀ : v-μ ≤ y-44.599 := by linarith
  have h₁ : 0 ≤ v-μ := by linarith only [hb,hw]
  unfold cellMass
  apply mul_le_mul hr _ (Real.exp_pos _).le (by linarith)
  apply Real.exp_le_exp.mpr
  linarith only [mul_nonneg (sub_nonneg.mpr h₀) (show 0 ≤ v-μ+b by linarith only [hw]),
    sq_nonneg ((y-44.599)-(v-μ)),mul_nonneg h₁ (sub_nonneg.mpr hz)]
theorem edge_mono : Monotone edge := by
  intro i j hij
  unfold edge
  gcongr

theorem coarsePrice_le (ht : T ∈ classical.canonical) {l : ℝ} (hl : 0 ≤ l)
    (hd : 49.4+l ≤ x) (hx : x ≤ T 49.4) (F : ℕ → ℝ)
    (hf : ∀ j < 860, F j ∈ Icc (0:ℝ)
      (traceAverage (classical.source.map T) (T 49.4) (-edge (j+1)))) :
    coarsePrice x l F ≤ onBand (classical.fit T) 49.4 (T 49.4) l := by
  unfold coarsePrice onBand
  apply add_le_add
  · linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hd),sq_nonneg (T 49.4-x)]
  let g := fun j => leastTilt l (edge (j+1)) (traceFloor (F j) (-edge (j+1)))
  have h : ∀ j < 860, ∀ z ∈ Ioc (edge j) (edge (j+1)),
      g j ≤ tilted (classical.fit T) (T 49.4) l z := by
    intro j hj z hz
    have hh : edge (j+1) < 0 := (edge_mono (show j+1 ≤ 860 from hj)).trans_lt (by norm_num [edge])
    exact leastTilt_posPart hl hh.le hz.2 (signal_gap ht (hf j hj).1 (hf j hj).2 hh hz.2)
  refine le_trans ?_ (band_lower edge_mono ((best_of_canonical ht).tilted_formula _ _).1 860 g
    h (by norm_num [edge]) (by norm_num [edge]))
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  rw [mass (edge_mono (Nat.le_succ j))]

def PacketAt (T : ℝ → ℝ) (μ b : ℝ) : Prop :=
  ∃ R A B : ℝ, 13290000 ≤ R ∧ A ∈ Icc (1:ℝ) 1.26 ∧
    B ≤ 0.006 + 0.601*(A-1) ∧
    signalF (T 49.4-μ) A B
      (R * Real.exp (-(T 49.4-μ)*(b+(T 49.4-μ)/2))) ≤
      traceAverage (classical.source.map T) (T 49.4) (-b)

theorem row_lower (ht : T ∈ classical.canonical)
    (hx : 52.63 ≤ x) (hv : T 49.4 ∈ Icc x y) (hm : μ ∈ Icc (44.599:ℝ) 44.618)
    {l : ℝ} (hl : l ∈ Icc (0:ℝ) 0.125)
    (h : ∀ j < 860, PacketAt T μ (edge (j+1))) :
    bandTable x y l ≤ onBand (classical.fit T) 49.4 (T 49.4) l := by
  refine coarsePrice_le ht hl.1 (by linarith only [hx,hl.2]) hv.1 _ ?_
  intro j hj
  obtain ⟨R,A,B,hr,ha,hb,hq⟩ := h j hj
  have he : edge (j+1) ≤ 0 := (edge_mono (show j+1 ≤ 860 from hj)).trans (by norm_num [edge])
  have he' : -5.8 ≤ edge (j+1) := by
    unfold edge
    exact le_add_of_nonneg_right (by positivity)
  have hd : 8 ≤ x-44.618 := by linarith only [hx]
  have hp : 0 < cellMass y (edge (j+1)) := by unfold cellMass; positivity
  have hL := sub_le_sub hv.1 hm.2
  have hw : 2.2 ≤ T 49.4-μ+edge (j+1) := by linarith only [he',hL,hd]
  exact ⟨floorF_nonneg hd hp.le, (floorF_le hd hL ha hb hp
    (mass_le hr hv.2 hm.1 hw he le_rfl)).trans hq⟩
theorem band_cover (n : ℕ) (hh : 0 < h) (hv : x ≤ v) (hu : v ≤ x + n*h) :
    ∃ i < n+1, v ∈ Icc (x+i*h) (x+((i:ℝ)+1)*h) := by
  induction n with
  | zero =>
    refine ⟨0,by decide,?_⟩
    norm_num at hu ⊢
    exact ⟨hv, by linarith⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hu
    by_cases hx : v ≤ x+n*h
    · obtain ⟨j,hj,hv'⟩ := ih hx
      exact ⟨j,by omega,hv'⟩
    exact ⟨n,by omega,le_of_not_ge hx,hu⟩

def PacketPrices (T : ℝ → ℝ) := ∃ μ ∈ Icc (44.599:ℝ) 44.618,
  ∀ j < 860, PacketAt T μ (NoiseMesh.edge (j+1))

theorem price {n : ℕ} (hprice : GridPrices (n+1) x h l c)
    (ht : T ∈ classical.canonical) (hp : PacketPrices T)
    (hx : 52.63 ≤ x) (hl : l ∈ Icc (0:ℝ) 0.125) (hh : 0 < h)
    (hv : x ≤ T 49.4) (hu : T 49.4 ≤ x+((n:ℝ)+1)*h) :
    c ≤ onBand (classical.fit T) 49.4 (T 49.4) l := by
  obtain ⟨μ,hm,hp⟩ := hp
  by_cases hy : T 49.4 ≤ x+n*h
  · obtain ⟨i,hi,hv⟩ := band_cover n hh hv hy
    have he := hx.trans (le_add_of_nonneg_right (show 0 ≤ i*h by positivity))
    exact (hprice i hi).trans (row_lower ht he hv hm hl hp)
  have he := hx.trans (le_add_of_nonneg_right (show 0 ≤ n*h by positivity))
  exact (hprice n n.lt_succ_self).trans (row_lower ht he ⟨le_of_not_ge hy,hu⟩ hm hl hp)


theorem low_grid : GridPrices 2 52.63 0.255 0 0.9408 := by
  have he := EndBand.grid_sound (by decide) (by decide) (by decide) EndBand.side_low
  norm_num at he
  norm_num
  exact he

theorem high_grid : GridPrices 1 54.15 0.1 0 0.9408 := by
  have he := EndBand.grid_sound (by decide) (by decide) (by decide) EndBand.side_high
  norm_num at he
  norm_num
  exact he

theorem clear_sides (ht : T ∈ classical.canonical) (hp : PacketPrices T)
    (hi : Incumbent (classical.fit T)) (hv : T 49.4 ∈ Ioo (52.63:ℝ) 54.25) :
    T 49.4 ∈ Ioo (53.14:ℝ) 54.15 := by
  have hb := best_of_canonical ht
  have hh : row 0.04 (R (classical.fit T)) 49.4 (T 49.4) < 0.9408 :=
    (hb.selected _ 44.864).trans_lt hi
  have h₀ : onBand (classical.fit T) 49.4 (T 49.4) 0 < 0.9408 := by
    rw [hb.band_identity (hb.selected _) 0] at hh
    linarith only [hh,off_nonneg (classical.fit T) (T 49.4)]
  constructor
  · refine lt_of_not_ge (fun ha => not_le_of_gt h₀ ?_)
    exact price (n:=1) low_grid ht hp le_rfl (by norm_num) (by norm_num) hv.1.le
      (by norm_num; linarith only [ha])
  refine lt_of_not_ge (fun ha => not_le_of_gt h₀ ?_)
  exact price (n:=0) high_grid ht hp (by norm_num) (by norm_num) (by norm_num) ha
    (by norm_num; linarith only [hv.2])

theorem edge_price (hg : BandTables) (ht : T ∈ classical.canonical) (hp : PacketPrices T)
    (hi : Incumbent (classical.fit T)) (hv : T 49.4 ∈ Ioo (52.63:ℝ) 54.25) :
    T 49.4 ∈ Ioo (53.55:ℝ) 54.15 ∧
    (∫ z in Ioc (-1.5:ℝ) 7, tilted (classical.fit T) (T 49.4) 0.125 z ∂noise) < -0.0001638169 := by
  obtain ⟨hl,hu⟩ := clear_sides ht hp hi hv
  have hb := best_of_canonical ht
  have hh : row 0.04 (R (classical.fit T)) 49.4 (T 49.4) < 0.9408 :=
    (hb.selected _ 44.864).trans_lt hi
  have hl' : 53.55 < T 49.4 := by
    apply lt_of_not_ge
    intro hn
    have h₀ := price (n:=81) hg.1 ht hp (by norm_num) (by norm_num)
      (by norm_num) hl.le (by norm_num; linarith only [hn])
    rw [hb.band_identity (hb.selected _) 0] at hh
    linarith only [hh,h₀,off_nonneg (classical.fit T) (T 49.4)]
  refine ⟨⟨hl',hu⟩,?_⟩
  have h₀ := price (n:=239) hg.2 ht hp (by norm_num) (by norm_num)
    (by norm_num) hl'.le (by norm_num; linarith only [hu])
  rw [hb.band_identity (hb.selected _) 0.125] at hh
  have ha : |T 49.4| ≤ 54.3 := abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩
  linarith only [hh,h₀,sharp_outside ht ha]

end Wits.Gaussian.V14.Inward.Jumps.Packet

end
end

-- V14NewShiftTilt bb29df764af4edee5756ba7aa0625f3c9dd99b8b9a951a889dcf7b1c62a0ab5e
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Packet
open Remote Reference Parameters Adjacent Reach
open Reach.Joint.Window Reach.Joint.Window.EndpointGrid Reach.Joint.Window.EndpointGrid.NoiseMesh
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {δ d L A B p X f F e b z l c t u : ℝ}

theorem shift_floor (hδ : 0 ≤ δ) (hd : 8 ≤ d) (hL : 8.012 ≤ L)
    (hx : d ≤ L+δ) (ha : A ∈ Icc (1:ℝ) 1.26) (hb : B ≤ 0.006+0.601*(A-1))
    (hp : 0 < p) (hX : p ≤ X) :
    floorF d p ≤ (1+0.135*δ)*signalF L A B X := by
  refine (floorF_le hd hx ha hb hp hX).trans ?_
  have hx0 := hp.trans_le hX
  have ha0 : 0 < A := by linarith only [ha.1]
  have hm : A ≤ 0.135*(L*A-B) := by
    linarith only [mul_le_mul_of_nonneg_right hL ha0.le,hb,ha0]
  unfold signalF
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hm (mul_nonneg hx0.le hδ)]

private theorem trace_cap (hc : 0 < c) (h : F ≤ u) (hu : 0 ≤ u) :
    traceFloor F c ≤ u :=
  max_le ((sub_le_self F (by positivity : 0 ≤ (max (1-c*F) 0)^2/(0.734*c))).trans h) hu

private theorem trace_move (hd : 0 ≤ δ) (hc : 1.5 ≤ c)
    (hf : 0 ≤ f) (hh : c*f ≤ 1) (hF : F ≤ (1+0.135*δ)*f) :
    traceFloor F c ≤ traceFloor f c + 0.336*δ := by
  have hc0 : 0 < c := by linarith only [hc]
  have hq : 0.135*f ≤ 0.09 := by
    linarith only [hh,mul_le_mul_of_nonneg_right hc hf]
  have hm : F ≤ f+0.09*δ := by linarith only [hF,mul_le_mul_of_nonneg_left hq hd]
  let x := 1-c*f
  let y := max (1-c*F) 0
  have hx : 0 ≤ x := sub_nonneg.mpr hh
  have hx' : x ≤ 1 := sub_le_self _ (mul_nonneg hc0.le hf)
  have hxy : x-y ≤ c*(0.09*δ) := by
    have hy : 1-c*F ≤ y := le_max_left _ _
    unfold x
    linarith only [hy,mul_le_mul_of_nonneg_left hm hc0.le]
  have hs : x^2/(0.734*c)-y^2/(0.734*c) ≤ 0.246*δ := by
    rw [← sub_div,div_le_iff₀ (by positivity : 0 < 0.734*c)]
    have h₁ := mul_le_mul_of_nonneg_left hxy hx
    have h₂ := mul_le_mul_of_nonneg_right hx' (show 0 ≤ c*(0.09*δ) by positivity)
    calc
      x^2-y^2 = 2*(x*(x-y))-(x-y)^2 := by ring
      _ ≤ 2*(x*(x-y)) := sub_le_self _ (sq_nonneg _)
      _ ≤ 2*(1*(c*(0.09*δ))) := mul_le_mul_of_nonneg_left (h₁.trans h₂) (by norm_num)
      _ ≤ _ := by
        rw [show 2*(1*(c*(0.09*δ))) = 0.18*(c*δ) by ring,
          show 0.246*δ*(0.734*c) = 0.180564*(c*δ) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hc0.le hd)
  have ha : f-x^2/(0.734*c) ≤ traceFloor f c := by
    unfold traceFloor
    rw [max_eq_left (show 0 ≤ 1-c*f from hx)]
    exact le_max_left _ _
  apply max_le
  · change F-y^2/(0.734*c) ≤ _
    linarith only [hm,hs,ha]
  exact add_nonneg (le_max_right _ _) (by positivity)

private theorem moving_minimum (hd : 0 ≤ δ) (hl : 0 ≤ l)
    (hc : 1 ≤ c) (hc' : c ≤ 1.725)
    (ht : t ∈ Icc (0:ℝ) 0.75) (hu : u ∈ Icc (0:ℝ) 0.75)
    (hm : l/c ≤ t) (hm' : l/c ≤ u) (hg : u ≤ t+0.336*δ) :
    c*u^2-2*l*u ≤ c*t^2-2*l*t+0.88*δ := by
  have hc0 : 0 < c := by linarith only [hc]
  rcases le_total u t with h|h
  · have h₁ := (div_le_iff₀ hc0).mp hm
    have h₂ := (div_le_iff₀ hc0).mp hm'
    have h₃ : 0 ≤ c*(t+u)-2*l := by linarith only [h₁,h₂]
    linarith only [mul_nonneg (sub_nonneg.mpr h) h₃,hd]
  have hs : c*(t+u) ≤ 1.725*1.5 :=
    mul_le_mul hc' (by linarith only [ht.2,hu.2]) (add_nonneg ht.1 hu.1) (by norm_num)
  have hq : u-t ≤ 0.336*δ := by linarith only [hg]
  have hh := mul_le_mul hs hq (sub_nonneg.mpr h) (by norm_num)
  linarith only [hh,hd,mul_nonneg hl (sub_nonneg.mpr h)]

theorem shift_tilt (hd : δ ∈ Icc (0:ℝ) 0.9) (hl : l ∈ Icc (0:ℝ) 0.125)
    (hb : b ∈ Icc (-5.8:ℝ) (-1.5)) (hz : z ≤ b) (hf : 0 ≤ f)
    (hF : F ≤ (1+0.135*δ)*f) (he : traceFloor f (-b) ≤ max e 0) :
    leastTilt l b (traceFloor F (-b)) ≤
      (1-l*z)*e^2-2*l*e + 0.88*δ + 0.5*δ*e^2 := by
  have hδ := hd.1
  have hl0 := hl.1
  have hc : 1.5 ≤ -b := by linarith only [hb.2]
  have h0 : 0 < -b := by linarith only [hc]
  have hb0 := neg_pos.mp h0
  have ha : 1 ≤ 1-l*b := by linarith only [mul_nonpos_of_nonneg_of_nonpos hl0 hb0.le]
  have ha' : 1-l*b ≤ 1.725 := by
    linarith only [mul_le_mul hl.2 (by linarith only [hb.1] : -b ≤ 5.8) h0.le (by norm_num)]
  rcases le_or_gt ((-b)*f) 1 with h|h
  · have hj := trace_move hδ hc hf h hF
    have hq : f ≤ 2/3 := by linarith only [h,mul_le_mul_of_nonneg_right hc hf]
    have hq' : F ≤ 0.75 := by
      linarith only [hF,mul_le_mul hd.2 hq hf (by norm_num : (0:ℝ) ≤ 0.9),hq]
    have hk : l/(1-l*b) ≤ 0.75 := (div_le_iff₀ (by linarith only [ha])).mpr
      (by linarith only [ha,hl.2])
    have hr := leastTilt_posPart hl0 hb0.le hz he
    have hg : leastTilt l b (traceFloor F (-b)) ≤
        leastTilt l b (traceFloor f (-b))+0.88*δ := by
      apply moving_minimum hδ hl0 ha ha'
      · exact ⟨(le_max_right _ _).trans (le_max_left _ _),
          max_le ((traceFloor_le hf h0).trans (by linarith only [hq])) hk⟩
      · exact ⟨(le_max_right _ _).trans (le_max_left _ _),
          max_le (trace_cap h0 hq' (by norm_num)) hk⟩
      · exact le_max_right _ _
      · exact le_max_right _ _
      apply max_le
      · exact hj.trans (add_le_add (le_max_left _ _) le_rfl)
      exact (le_max_right _ _).trans (le_add_of_nonneg_right (by positivity))
    linarith only [hg,hr,mul_nonneg hδ (sq_nonneg e)]
  have hf' : 0 < f := pos_of_mul_pos_right (by linarith only [h] : 0 < -b*f) h0.le
  have hf0 : traceFloor f (-b) = f := by
    rw [traceFloor,max_eq_right (by linarith only [h] : 1- -b*f ≤ 0)]
    simp [max_eq_left hf]
  rw [hf0] at he
  have hx : f ≤ e := (le_max_iff.mp he).resolve_right (not_le.mpr hf')
  have he0 := hf'.trans_le hx
  have ha0 : 0 ≤ 1+0.135*δ := by positivity
  have hcap := trace_cap h0 (hF.trans (mul_le_mul_of_nonneg_left hx ha0))
    (mul_nonneg ha0 he0.le)
  have hprice := leastTilt_posPart hl0 hb0.le (le_refl b) (hcap.trans (le_max_left _ _))
  have hk : (1+0.135*δ)^2 - 1 ≤ 0.287*δ := by
    linarith only [mul_le_mul_of_nonneg_left hd.2 hδ,hδ]
  have hp : (1-l*b)*((1+0.135*δ)^2-1) ≤ 0.5*δ := by
    have hm := mul_le_mul_of_nonneg_left hk (by linarith only [ha] : 0 ≤ 1-l*b)
    linarith only [hm,mul_le_mul_of_nonneg_right ha' hδ,hδ]
  have hq := mul_le_mul_of_nonneg_right hp (sq_nonneg e)
  have hz' := mul_nonneg (mul_nonneg hl0 (sub_nonneg.mpr hz)) (sq_nonneg e)
  linarith only [hprice,hq,hz',mul_nonneg (mul_nonneg hl0 he0.le) hδ,hδ]

end Wits.Gaussian.V14.Inward.Jumps.Packet

end
end

-- V14NewShiftMass bc967596d026631098027b357afd7f3500469a50e53142eac292946e2ef62eae
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Packet
open Remote Reference Parameters InlineTransfer Adjacent ClassicalBounds Central
open Reach.Joint.Window Reach.Joint.Window.EndpointGrid Reach.Joint.Window.EndpointGrid.NoiseMesh
set_option maxHeartbeats 14000000
set_option maxRecDepth 51000
set_option Elab.async false

private theorem endpoint_tail : classical.source.real (Ici 49.4) ≤ 2.5417e-23 := by
  have hh : dens classical 49.4 ≤ 5.0728e-23 :=
    strip_upper (n:=48807200) (m:=157288000000000000000000000000)
      (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rw [state_noise]
  apply le_trans (mills67 (by norm_num : (0:ℝ) < 49.4/5)).2
  unfold series6 series4
  rw [state_bell]
  norm_num at hh ⊢
  linarith only [hh]

private theorem dens_caps {x : ℝ} (hx : x ≤ 49.4) :
    dens classical x ≤ 2.2*2.5417e-23 * Real.exp (2.2*(49.4-x)) := by
  have he : -(x^2)/50 ≤ -(49.4^2)/50 + 2.2*(49.4-x) := by
    linarith only [sq_nonneg (x-49.4),hx]
  calc
    _ ≤ dens classical 49.4 * Real.exp (2.2*(49.4-x)) := by
      rw [Outer.Debit.dens_eq (p:=classical) rfl,Outer.Debit.dens_eq (p:=classical) rfl,
        mul_assoc,←Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [state_caps.2]) (Real.exp_pos _).le

theorem shift_tail {r : ℝ} (hr : r ≤ 49.4) :
    classical.source.real (Ici r) ≤ 2.5417e-23 * Real.exp (2.2*(49.4-r)) := by
  letI : NullSingletonClass classical.source := ⟨fun z => gaussianReal_absolutelyContinuous 0
    classical.Vpos (measure_singleton z)⟩
  have hd (x : ℝ) : HasDerivAt (fun y => -2.5417e-23 * Real.exp (2.2*(49.4-y)))
      (2.2*2.5417e-23 * Real.exp (2.2*(49.4-x))) x := by
    convert ((((hasDerivAt_id' x).const_sub 49.4).const_mul 2.2).exp.const_mul
      (-2.5417e-23)) using 1
    ring
  have hi : IntervalIntegrable (fun x => 2.2*2.5417e-23 * Real.exp (2.2*(49.4-x)))
      volume r 49.4 := Continuous.intervalIntegrable (by fun_prop) _ _
  have hh := intervalIntegral.integral_mono_on hr
    ((Outer.continuous_dens (p:=classical) rfl).intervalIntegrable r 49.4) hi
    (fun x hx => dens_caps hx.2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi,
    sub_self,mul_zero,Real.exp_zero] at hh
  have hs := Outer.integrate_density classical (fun _ => 1) hr
  simp only [setIntegral_const,smul_eq_mul,mul_one,one_mul] at hs
  rw [←Ioi_diff_Ioi,measureReal_diff (Ioi_subset_Ioi hr) measurableSet_Ioi,
    measureReal_congr Ioi_ae_eq_Ici,measureReal_congr Ioi_ae_eq_Ici] at hs
  linarith only [endpoint_tail,hh,hs]

theorem shift_mass {r v μ y b q : ℝ} (hr : r ∈ Icc (48.5:ℝ) 49.4)
    (h6 : 3.378e-16 ≤ classical.source.real (Ico q r)) (hy : v+(49.4-r) ≤ y)
    (hm : μ ∈ Icc (44.599:ℝ) 44.618) (hv : 52.63 ≤ v)
    (hb : b ∈ Icc (-5.8:ℝ) (-1.5)) :
    cellMass y b ≤ (classical.source.real (Ico q r) / classical.source.real (Ici r)) *
      Real.exp (-(v-μ)*(b+(v-μ)/2)) := by
  let δ := 49.4-r
  let S := classical.source.real (Ico q r) / classical.source.real (Ici r)
  have hd : 0 ≤ δ := sub_nonneg.mpr hr.2
  have hs : 0 < classical.source.real (Ici r) :=
    (Outer.Q_pos classical r).trans_le (measureReal_mono Ioi_subset_Ici_self)
  have hS : 0 ≤ S := div_nonneg measureReal_nonneg hs.le
  have hs' : 13290000 ≤ S * Real.exp (2.2*δ) := by
    unfold S
    rw [div_mul_eq_mul_div,le_div_iff₀ hs]
    have he := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (2.2*δ)).le
    have hu : classical.source.real (Ici r) ≤ 2.5417e-23 * Real.exp (2.2*δ) := shift_tail hr.2
    linarith only [hu,he,Real.exp_pos (2.2*δ)]
  have hgap : 2.2 ≤ v-μ+b := by linarith only [hv,hm.2,hb.1]
  refine (mass_le (μ:=μ) (b:=b) hs' hy hm.1 (by linarith only [hgap,hr.2])
    (by linarith only [hb.2]) (le_refl b)).trans ?_
  rw [mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hS
  apply Real.exp_le_exp.mpr
  unfold δ
  have ht := mul_nonneg hd (sub_nonneg.mpr hgap)
  unfold δ at ht
  linarith only [ht,sq_nonneg (49.4-r)]

end Wits.Gaussian.V14.Inward.Jumps.Packet

end
end

-- V14NewShiftPrice 595b0f291f37f7710129a323224f0fdb1a7d1431ef993d1f48ff23d9c6b602be
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Packet
open Remote Reference Parameters Adjacent Reach ClassicalBounds
open Reach.Joint.Window Reach.Joint.Window.EndpointGrid Reach.Joint.Window.EndpointGrid.NoiseMesh
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
set_option Elab.async false

private theorem volume_band : noise.real testBand ≤ 0.071 := by
  letI : NullSingletonClass noise := ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero
    (measure_singleton y)⟩
  rw [testBand,←measureReal_congr Ioc_ae_eq_Icc,mass (by norm_num)]
  exact EndBand.tailMass

private theorem cost_band {T : ℝ → ℝ} {v l δ : ℝ}
    (ht : T ∈ classical.canonical) (hd : 0 ≤ δ) :
    Integrable (fun z => tilted (classical.fit T) v l z + 0.88*δ +
      0.5*δ*(v-classical.fit T (v+z))^2) noise ∧
    (∫ z in testBand, tilted (classical.fit T) v l z + 0.88*δ +
      0.5*δ*(v-classical.fit T (v+z))^2 ∂noise) ≤
      (∫ z in testBand, tilted (classical.fit T) v l z ∂noise) +
      0.88*δ*0.071 + 0.5*δ*R (classical.fit T) v := by
  have hb := best_of_canonical ht
  have hi := (hb.tilted_formula v l).1
  have hj : Integrable (fun z => (v-classical.fit T (v+z))^2) noise :=
    R_integrable hb.cont (by norm_num : (0:ℝ) ≤ 8) hb.growth v
  have hk : Integrable (fun _ : ℝ => 0.88*δ) noise := integrable_const _
  have hm := hj.const_mul (0.5*δ)
  refine ⟨(hi.add hk).add hm,?_⟩
  have hu : Integrable (fun z => tilted (classical.fit T) v l z + 0.88*δ) noise := hi.add hk
  rw [integral_add hu.integrableOn hm.integrableOn,
    integral_add hi.integrableOn hk.integrableOn,integral_const_mul (0.5*δ),
    setIntegral_const,smul_eq_mul,mul_comm (noise.real testBand)]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left volume_band (by positivity)))
    (mul_le_mul_of_nonneg_left (setIntegral_le_integral hj (.of_forall fun _ => sq_nonneg _))
      (by positivity : 0 ≤ (0.5:ℝ)*δ))

theorem coarsePrice_shift {T : ℝ → ℝ} {r v x l : ℝ}
    (ht : T ∈ classical.canonical) (hr : r ∈ Icc (48.5:ℝ) 49.4)
    (hl : l ∈ Icc (0:ℝ) 0.125) (hd : 49.4+l ≤ x) (hx : x ≤ v+((49.4:ℝ)-r))
    (hp : 0 < (classical.source.map T).real (Ici v)) (F : ℕ → ℝ)
    (hf : ∀ j < 860, F j ≤ (1+0.135*((49.4:ℝ)-r))*
      traceAverage (classical.source.map T) v (-edge (j+1))) :
    coarsePrice x l F ≤ onBand (classical.fit T) r v l +
      0.88*((49.4:ℝ)-r)*0.071 + 0.5*((49.4:ℝ)-r)*R (classical.fit T) v := by
  letI : IsProbabilityMeasure (classical.source.map T) :=
    (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hm : Monotone (classical.fit T) := post_mono _
  have hδ : (49.4:ℝ)-r ∈ Icc (0:ℝ) 0.9 :=
    ⟨sub_nonneg.mpr hr.2,by linarith only [hr.1]⟩
  let g := fun j => leastTilt l (edge (j+1)) (traceFloor (F j) (-edge (j+1)))
  have h : ∀ j < 860, ∀ z ∈ Ioc (edge j) (edge (j+1)), g j ≤
      tilted (classical.fit T) v l z + 0.88*((49.4:ℝ)-r) +
      0.5*((49.4:ℝ)-r)*(v-classical.fit T (v+z))^2 := by
    intro j hj z hz
    have hb : edge (j+1) ∈ Icc (-5.8:ℝ) (-1.5) :=
      ⟨(show (-5.8:ℝ) ≤ edge 0 by norm_num [edge]).trans (edge_mono (Nat.zero_le _)),
        (edge_mono (show j+1 ≤ 860 from hj)).trans (by norm_num [edge])⟩
    have ha := trace_point (neg_pos.mpr (by linarith only [hb.2] : edge (j+1) < 0)) hp
    rw [sub_neg_eq_add] at ha
    exact shift_tilt hδ hl hb hz.2 (prefix_average hp _).1 (hf j hj)
      (ha.trans (max_le_max (sub_le_sub le_rfl (hm (add_le_add le_rfl hz.2))) le_rfl))
  obtain ⟨hi,hh⟩ := cost_band (v:=v) (l:=l) ht hδ.1
  have hu := (band_lower edge_mono hi 860 g h (by norm_num [edge]) (by norm_num [edge])).trans hh
  unfold coarsePrice onBand
  rw [show ∀ a b c d : ℝ, a+b+c+d = a+(b+c+d) from fun a b c d => by ring]
  apply add_le_add
  · linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hd),sq_nonneg (v+((49.4:ℝ)-r)-x)]
  refine le_trans (le_of_eq ?_) hu
  apply Finset.sum_congr rfl
  intro j _
  rw [mass (edge_mono (Nat.le_succ j))]

end Wits.Gaussian.V14.Inward.Jumps.Packet

end
end

-- V14NewReachMoments 357ae9bb44ad9b298ebb818ad6ea2d20c6b9a25f2f80eefbc749cc6f887b1e65
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23.Nominal
open Central Reference Outer.Debit InlineTransfer Rebase
set_option maxHeartbeats 9800000
set_option maxRecDepth 24000
set_option Elab.async false
variable {a b m e l u v t : ℝ} {F T P : ℝ → ℝ} {p : Piece}

def Positive (a b : ℝ) := 0 < classical.source.real (Ico a b)

theorem Positive.ne (h : Positive a b) : classical.source (Ioo a b) ≠ 0 := by
  letI : NullSingletonClass classical.source := ⟨fun z => gaussianReal_absolutelyContinuous 0
    classical.Vpos (measure_singleton z)⟩
  intro hz
  unfold Positive at h
  rw [←measureReal_congr Ioo_ae_eq_Ico,measureReal_def,hz,ENNReal.toReal_zero] at h
  exact lt_irrefl _ h

theorem Positive.prob (h : Positive a b) : IsProbabilityMeasure (segment a b) :=
  cond_isProbabilityMeasure h.ne

theorem Positive.lp (h : Positive a b) (hf : Continuous F) :
    MemLp F 2 (segment a b) := by
  apply (memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable).mpr
  have hi : IntegrableOn (fun x => F x^2) (Ioo a b) classical.source :=
    (hf.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  exact hi.smul_measure (ENNReal.inv_ne_top.mpr h.ne)

theorem Positive.signal (h : Positive a b) (ht : T ∈ classical.canonical) (s : Bool) :
    MemLp (orient s T) 2 (segment a b) := by
  have hp : Remote.Policy classical (orient s T) (orient s (classical.fit T)) := by
    cases s
    · exact Remote.reflect_policy (Remote.canonical_policy ht)
    exact Remote.canonical_policy ht
  apply (memLp_two_iff_integrable_sq hp.adm.sig.aestronglyMeasurable).mpr
  have hi := (signal_moment classical.source_moment.1 hp.adm).1
  exact (hi.integrableOn (s:=Ioo a b)).smul_measure (ENNReal.inv_ne_top.mpr h.ne)

def Statistics (a b : ℝ) (F : ℝ → ℝ) (m l u t : ℝ) :=
  (∫ x, F x ∂segment a b) ∈ Icc l u ∧
  Real.sqrt (∫ x, (F x-m)^2 ∂segment a b) ≤ t

theorem stats (h : Positive a b) (hf : Continuous F) (ht : 0 ≤ t)
    (hl : (∫ x in Ioc a b, l-F x ∂classical.source) ≤ 0)
    (hu : (∫ x in Ioc a b, F x-u ∂classical.source) ≤ 0)
    (hs : (∫ x in Ioc a b, (F x-m)^2-t^2 ∂classical.source) ≤ 0) :
    Statistics a b F m l u t := by
  haveI := h.prob
  have he (f : ℝ → ℝ) (hf : (∫ x in Ioc a b, f x ∂classical.source) ≤ 0) :
      (∫ x, f x ∂segment a b) ≤ 0 := by
    rw [segment_integral]
    exact div_nonpos_of_nonpos_of_nonneg hf (le_of_lt h)
  have h₁ := he _ hl
  have h₂ := he _ hu
  have h₃ := he _ hs
  have hi := (h.lp hf).integrable (by norm_num)
  have hj : Integrable (fun x => (F x-m)^2) (segment a b) :=
    ((h.lp hf).sub (memLp_const m)).integrable_sq
  rw [integral_sub (integrable_const _) hi] at h₁
  rw [integral_sub hi (integrable_const _)] at h₂
  rw [integral_sub hj (integrable_const _)] at h₃
  simp only [integral_const,probReal_univ,one_smul] at h₁ h₂ h₃
  exact ⟨⟨sub_nonpos.mp h₁,sub_nonpos.mp h₂⟩,Real.sqrt_le_iff.mpr ⟨ht,sub_nonpos.mp h₃⟩⟩

theorem Statistics.approx (hh : Statistics a b P m l u t) (h : Positive a b)
    (hp : MemLp P 2 (segment a b)) (hf : MemLp F 2 (segment a b))
    (he : Real.sqrt (∫ x, (F x-P x)^2 ∂segment a b) ≤ e) :
    Statistics a b F m (l-e) (u+e) (t+e) := by
  haveI := h.prob
  have hd := abs_le.mp (mean_error hf hp he).1
  have hm := (V13.Tail.rms_triangle (f:=F) (g:=P) (h:=fun _ => m)
    (hf.sub hp) (hp.sub (memLp_const m))).trans (add_le_add he hh.2)
  constructor
  · constructor <;> linarith only [hd.1,hd.2,hh.1.1,hh.1.2]
  exact hm.trans_eq (add_comm ..)

theorem Statistics.uniform (hh : Statistics a b P m l u t) (h : Positive a b)
    (hp : Continuous P) (hf : Continuous F) (he : 0 ≤ e)
    (hc : ∀ x ∈ Ioo a b, |F x-P x| ≤ e) :
    Statistics a b F m (l-e) (u+e) (t+e) := by
  haveI := h.prob
  have h₁ := h.lp hp
  have h₂ := h.lp hf
  refine hh.approx h h₁ h₂ (Real.sqrt_le_iff.mpr ⟨he,?_⟩)
  have hi : Integrable (fun x => (F x-P x)^2) (segment a b) := (h₂.sub h₁).integrable_sq
  refine le_trans (integral_mono_ae hi (integrable_const (e^2)) ?_) (by simp)
  filter_upwards [ae_cond_mem (μ:=classical.source) (show MeasurableSet (Ioo a b) from measurableSet_Ioo)] with y hy
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hc y hy) 2

theorem Statistics.variance (hh : Statistics a b F m l u t) (h : Positive a b)
    (hf : MemLp F 2 (segment a b)) :
    (∫ x, (F x-(∫ y, F y ∂segment a b))^2 ∂segment a b) ≤ t^2 := by
  haveI := h.prob
  have he : MemLp (fun x => F x-m) 2 (segment a b) := hf.sub (memLp_const m)
  have hv := variance_bound (α:=m) he
  rw [integral_sub (hf.integrable (by norm_num)) (integrable_const _)] at hv
  simp only [integral_const,probReal_univ,one_smul,add_sub_cancel] at hv
  exact hv.trans (Real.sqrt_le_iff.mp hh.2).2
end Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23.Nominal

end
end

-- V14NewReachKernel fbdd41b032e1c77b2c8a443cb4083e80346d5d3a870420634f92ce16aa8ddf8b
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23.Nominal
open Central Reference Outer.Debit InlineTransfer
set_option maxHeartbeats 9800000
set_option maxRecDepth 24000
set_option Elab.async false
variable {x y a b L M : ℝ}
/-- A polynomial whose product with the Gaussian density supplies an
    integral majorant. The coordinates are y = (x-L)/10. -/
def G (d : Fin 10 → ℝ) (y : ℝ) :=
  d 0 + d 1*y + d 2*y^2 + d 3*y^3 + d 4*y^4 + d 5*y^5 + d 6*y^6 + d 7*y^7 + d 8*y^8 + d 9*y^9
def D (d : Fin 10 → ℝ) (y : ℝ) :=
  d 1 + 2*d 2*y^1 + 3*d 3*y^2 + 4*d 4*y^3 + 5*d 5*y^4 + 6*d 6*y^5 + 7*d 7*y^6 + 8*d 8*y^7 + 9*d 9*y^8
theorem slope_kernel (d : Fin 10 → ℝ) (x : ℝ) :
    HasDerivAt (G d) (D d x) x := by
  have h := hasDerivAt_id' x
  have h₀ := hasDerivAt_const x (d 0)
  have h₁ := h₀.add (h.const_mul (d 1))
  have h2 := h₁.add ((h.pow 2).const_mul (d 2))
  have h3 := h2.add ((h.pow 3).const_mul (d 3))
  have h4 := h3.add ((h.pow 4).const_mul (d 4))
  have h5 := h4.add ((h.pow 5).const_mul (d 5))
  have h6 := h5.add ((h.pow 6).const_mul (d 6))
  have h7 := h6.add ((h.pow 7).const_mul (d 7))
  have h8 := h7.add ((h.pow 8).const_mul (d 8))
  have h9 := h8.add ((h.pow 9).const_mul (d 9))
  refine HasDerivAt.congr_deriv (h9) (Eq.symm ?_)
  unfold D
  norm_num
  ring

theorem certificate {q : ℝ → ℝ} {h : ℝ} (d : Fin 10 → ℝ)
    (hq : Continuous q) (ha : L ≤ a) (hab : a ≤ b) (hb : (b-L)/10 ≤ M)
    (hr : dens classical b ≤ 1e-5*dens classical a) (hn : 0 ≤ h)
    (hl : G d ((a-L)/10) ≤ -(h*1e-5)) (hu : -h ≤ G d ((b-L)/10))
    (ht : ∀ y ∈ Icc 0 M, q y ≤ (L+10*y)/25*G d y-D d y/10) :
    (∫ x in Ioc a b, q ((x-L)/10) ∂classical.source) ≤ 0 := by
  let F := fun x => -(G d ((x-L)/10))*dens classical x
  let f := fun x => (x/25*G d ((x-L)/10)-D d ((x-L)/10)/10)*dens classical x
  have hd (x : ℝ) : HasDerivAt F (f x) x := by
    have h₀ := ((hasDerivAt_id' x).sub_const L).div_const 10
    have h₁ := (slope_kernel d ((x-L)/10)).comp x h₀
    refine HasDerivAt.congr_deriv (h₁.fun_neg.fun_mul (Outer.source_d (p:=classical) rfl x)) (Eq.symm ?_)
    unfold f
    simp only [Function.comp_apply]
    ring
  have hc := Outer.continuous_dens (p:=classical) rfl
  have hi : IntervalIntegrable f volume a b :=
    Continuous.intervalIntegrable (by unfold f G D;fun_prop) _ _
  rw [Outer.integrate_density classical _ hab]
  refine le_trans (b:=∫ x in a..b, f x)
    (intervalIntegral.integral_mono_on hab (Continuous.intervalIntegrable (by fun_prop) _ _) hi ?_) ?_
  · intro z hz
    refine mul_le_mul_of_nonneg_right ?_ (show 0 ≤ dens classical z from gaussianPDFReal_nonneg ..)
    have hh := ht ((z-L)/10) ⟨by linarith only [ha,hz.1],by linarith only [hb,hz.2]⟩
    rwa [show L+10*((z-L)/10) = z by ring] at hh
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
  unfold F
  linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ dens classical a from gaussianPDFReal_nonneg ..),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ dens classical b from gaussianPDFReal_nonneg ..),
    mul_le_mul_of_nonneg_left hr hn]

def box5 (a b : ℝ) := a ∈ Icc (31.972085:ℝ) 31.972109 ∧ b ∈ Icc (40.36966:ℝ) 40.37367
def box6 (a b : ℝ) := a ∈ Icc (40.36966:ℝ) 40.37367 ∧ b ∈ Icc (48.5:ℝ) 49.4

theorem ratio5 (hc : box5 a b) : dens classical b ≤ 1e-5*dens classical a := by
  have he := strip_radial (x:=a) (y:=31.9722) (by rw [abs_le];constructor <;> linarith only [hc.1.1,hc.1.2,le_abs_self (31.9722:ℝ)])
  have hh := strip_radial (x:=40.36) (y:=b)
    (by rw [abs_of_pos (by norm_num : (0:ℝ)<40.36)];linarith only [hc.2.1,le_abs_self b])
  linarith only [state_caps.1,state_floors.1,he,hh]

theorem ratio6 (hc : box6 a b) : dens classical b ≤ 1e-5*dens classical a := by
  have he := strip_radial (x:=a) (y:=40.3738) (by rw [abs_le];constructor <;> linarith only [hc.1.1,hc.1.2,le_abs_self (40.3738:ℝ)])
  have hh := strip_radial (x:=48.5) (y:=b)
    (by rw [abs_of_pos (by norm_num : (0:ℝ)<48.5)];linarith only [hc.2.1,le_abs_self b])
  linarith only [dens485 (p:=classical) rfl,state_floors.2.1,he,hh]

def P5 (y : ℝ) := 35.87772440555 + 0.29147078771*y + 0.02174511868*y^2 + (-0.00078678884)*y^3

def P6 (y : ℝ) := 44.5915739645 + 0.28020034542*y + 0.02356019732*y^2 + (-0.00067221664)*y^3

theorem enclosed {l r z : ℝ} (h : z ∈ Icc l r) (hl : 0 ≤ l) (i : ℕ) :
    l^i ≤ z^i ∧ z^i ≤ r^i :=
  ⟨pow_le_pow_left₀ hl h.1 _,pow_le_pow_left₀ (hl.trans h.1) h.2 _⟩
end Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23.Nominal

end
end

-- V14NewReachCubic5 61c8c0cb89c10bcc324ff7815086a3bd18368968ac16392ca6808c7e958a637b
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23.Nominal
open Central Reference Outer.Debit InlineTransfer
set_option maxHeartbeats 9800000
set_option maxRecDepth 24000
set_option Elab.async false
variable {x y a b L M : ℝ}

theorem low5 (hc : box5 a b) :
    (∫ x in Ioc a b, 35.899738-P5 ((x-31.972085)/10) ∂classical.source) ≤ 0 := by
  let d : Fin 10 → ℝ := ![(-0.0000077674723132),
    (-0.2202852814140129),
    0.0487424552818254,
    (-0.0134435898347878),
    0.0037935234915282,
    (-0.0010519234261795),
    0.000286869981332,
    (-0.0000769944476971),
    0.0000203513393511,
    0]
  have hv0 : d 0 = (-0.0000077674723132) := rfl
  have hv1 : d 1 = (-0.2202852814140129) := rfl
  have hv2 : d 2 = 0.0487424552818254 := rfl
  have hv3 : d 3 = (-0.0134435898347878) := rfl
  have hv4 : d 4 = 0.0037935234915282 := rfl
  have hv5 : d 5 = (-0.0010519234261795) := rfl
  have hv6 : d 6 = 0.000286869981332 := rfl
  have hv7 : d 7 = (-0.0000769944476971) := rfl
  have hv8 : d 8 = 0.0000203513393511 := rfl
  have hv9 : d 9 = 0 := rfl
  refine certificate (L:=31.972085) (M:=0.8401585) (h:=0.25) (q:=fun y => 35.899738-P5 y) d
    (by unfold P5;fun_prop) hc.1.1 (by linarith only [hc.1.2,hc.2.1])
    (by linarith only [hc.2.2]) (ratio5 hc) (by norm_num) ?_ ?_ ?_
  · have ha : (a-31.972085)/10 ∈ Icc (0:ℝ) 0.0000024 :=
      ⟨by linarith only [hc.1.1],by linarith only [hc.1.2]⟩
    generalize (a-31.972085)/10 = z at ha ⊢
    have hp := enclosed ha (by norm_num)
    simp only [G,hv0,hv1,hv2,hv3,hv4,hv5,hv6,hv7,hv8,hv9]
    linarith only [(hp 1).1,(hp 1).2,(hp 2).1,(hp 2).2,(hp 3).1,(hp 3).2,(hp 4).1,(hp 4).2,(hp 5).1,(hp 5).2,(hp 6).1,(hp 6).2,(hp 7).1,(hp 7).2,(hp 8).1,(hp 8).2]
  · have hb : (b-31.972085)/10 ∈ Icc (0.8397575:ℝ) 0.8401585 :=
      ⟨by linarith only [hc.2.1],by linarith only [hc.2.2]⟩
    generalize (b-31.972085)/10 = z at hb ⊢
    have hp := enclosed hb (by norm_num)
    simp only [G,hv0,hv1,hv2,hv3,hv4,hv5,hv6,hv7,hv8,hv9]
    linarith only [(hp 1).1,(hp 1).2,(hp 2).1,(hp 2).2,(hp 3).1,(hp 3).2,(hp 4).1,(hp 4).2,(hp 5).1,(hp 5).2,(hp 6).1,(hp 6).2,(hp 7).1,(hp 7).2,(hp 8).1,(hp 8).2]
  intro z hz
  have hp := enclosed hz (by norm_num)
  simp only [G,D,P5,hv0,hv1,hv2,hv3,hv4,hv5,hv6,hv7,hv8,hv9]
  linarith only [(hp 1).1,(hp 1).2,(hp 2).1,(hp 2).2,(hp 3).1,(hp 3).2,(hp 4).1,(hp 4).2,(hp 5).1,(hp 5).2,(hp 6).1,(hp 6).2,(hp 7).1,(hp 7).2,(hp 8).1,(hp 8).2,(hp 9).1,(hp 9).2]

theorem high5 (hc : box5 a b) :
    (∫ x in Ioc a b, P5 ((x-31.972085)/10)-35.899768 ∂classical.source) ≤ 0 := by
  let d : Fin 10 → ℝ := ![(-0.0000075138153039),
    0.2202898515633722,
    (-0.0487437944163041),
    0.0134439747110829,
    (-0.0037936320962449),
    0.0010519535416766,
    (-0.0002868781941276),
    0.0000769966519698,
    0,
    0]
  have hv0 : d 0 = (-0.0000075138153039) := rfl
  have hv1 : d 1 = 0.2202898515633722 := rfl
  have hv2 : d 2 = (-0.0487437944163041) := rfl
  have hv3 : d 3 = 0.0134439747110829 := rfl
  have hv4 : d 4 = (-0.0037936320962449) := rfl
  have hv5 : d 5 = 0.0010519535416766 := rfl
  have hv6 : d 6 = (-0.0002868781941276) := rfl
  have hv7 : d 7 = 0.0000769966519698 := rfl
  have hv8 : d 8 = 0 := rfl
  have hv9 : d 9 = 0 := rfl
  refine certificate (L:=31.972085) (M:=0.8401585) (h:=0.25) (q:=fun y => P5 y-35.899768) d
    (by unfold P5;fun_prop) hc.1.1 (by linarith only [hc.1.2,hc.2.1])
    (by linarith only [hc.2.2]) (ratio5 hc) (by norm_num) ?_ ?_ ?_
  · have ha : (a-31.972085)/10 ∈ Icc (0:ℝ) 0.0000024 :=
      ⟨by linarith only [hc.1.1],by linarith only [hc.1.2]⟩
    generalize (a-31.972085)/10 = z at ha ⊢
    have hp := enclosed ha (by norm_num)
    simp only [G,hv0,hv1,hv2,hv3,hv4,hv5,hv6,hv7,hv8,hv9]
    linarith only [(hp 1).1,(hp 1).2,(hp 2).1,(hp 2).2,(hp 3).1,(hp 3).2,(hp 4).1,(hp 4).2,(hp 5).1,(hp 5).2,(hp 6).1,(hp 6).2,(hp 7).1,(hp 7).2]
  · have hb : (b-31.972085)/10 ∈ Icc (0.8397575:ℝ) 0.8401585 :=
      ⟨by linarith only [hc.2.1],by linarith only [hc.2.2]⟩
    generalize (b-31.972085)/10 = z at hb ⊢
    have hp := enclosed hb (by norm_num)
    simp only [G,hv0,hv1,hv2,hv3,hv4,hv5,hv6,hv7,hv8,hv9]
    linarith only [(hp 1).1,(hp 1).2,(hp 2).1,(hp 2).2,(hp 3).1,(hp 3).2,(hp 4).1,(hp 4).2,(hp 5).1,(hp 5).2,(hp 6).1,(hp 6).2,(hp 7).1,(hp 7).2]
  intro z hz
  have hp := enclosed hz (by norm_num)
  simp only [G,D,P5,hv0,hv1,hv2,hv3,hv4,hv5,hv6,hv7,hv8,hv9]
  linarith only [(hp 1).1,(hp 1).2,(hp 2).1,(hp 2).2,(hp 3).1,(hp 3).2,(hp 4).1,(hp 4).2,(hp 5).1,(hp 5).2,(hp 6).1,(hp 6).2,(hp 7).1,(hp 7).2,(hp 8).1,(hp 8).2]

theorem square5 (hc : box5 a b) :
    (∫ x in Ioc a b, (P5 ((x-31.972085)/10)-35.9)^2-0.021817^2 ∂classical.source) ≤ 0 := by
  let d : Fin 10 → ℝ := ![(-0.0000001158553965),
    (-0.0002086878464423),
    0.0635921817867232,
    (-0.0091431289335885),
    0.0025817269455347,
    (-0.0007394441999065),
    0.0002020758318849,
    (-0.0000542361281465),
    0.0000143358109839,
    (-0.0000037340228508)]
  have hv0 : d 0 = (-0.0000001158553965) := rfl
  have hv1 : d 1 = (-0.0002086878464423) := rfl
  have hv2 : d 2 = 0.0635921817867232 := rfl
  have hv3 : d 3 = (-0.0091431289335885) := rfl
  have hv4 : d 4 = 0.0025817269455347 := rfl
  have hv5 : d 5 = (-0.0007394441999065) := rfl
  have hv6 : d 6 = 0.0002020758318849 := rfl
  have hv7 : d 7 = (-0.0000542361281465) := rfl
  have hv8 : d 8 = 0.0000143358109839 := rfl
  have hv9 : d 9 = (-0.0000037340228508) := rfl
  refine certificate (L:=31.972085) (M:=0.8401585) (h:=0) (q:=fun y => (P5 y-35.9)^2-0.021817^2) d
    (by unfold P5;fun_prop) hc.1.1 (by linarith only [hc.1.2,hc.2.1])
    (by linarith only [hc.2.2]) (ratio5 hc) (by norm_num) ?_ ?_ ?_
  · have ha : (a-31.972085)/10 ∈ Icc (0:ℝ) 0.0000024 :=
      ⟨by linarith only [hc.1.1],by linarith only [hc.1.2]⟩
    generalize (a-31.972085)/10 = z at ha ⊢
    have hp := enclosed ha (by norm_num)
    simp only [G,hv0,hv1,hv2,hv3,hv4,hv5,hv6,hv7,hv8,hv9]
    linarith only [(hp 1).1,(hp 1).2,(hp 2).1,(hp 2).2,(hp 3).1,(hp 3).2,(hp 4).1,(hp 4).2,(hp 5).1,(hp 5).2,(hp 6).1,(hp 6).2,(hp 7).1,(hp 7).2,(hp 8).1,(hp 8).2,(hp 9).1,(hp 9).2]
  · have hb : (b-31.972085)/10 ∈ Icc (0.8397575:ℝ) 0.8401585 :=
      ⟨by linarith only [hc.2.1],by linarith only [hc.2.2]⟩
    generalize (b-31.972085)/10 = z at hb ⊢
    have hp := enclosed hb (by norm_num)
    simp only [G,hv0,hv1,hv2,hv3,hv4,hv5,hv6,hv7,hv8,hv9]
    linarith only [(hp 1).1,(hp 1).2,(hp 2).1,(hp 2).2,(hp 3).1,(hp 3).2,(hp 4).1,(hp 4).2,(hp 5).1,(hp 5).2,(hp 6).1,(hp 6).2,(hp 7).1,(hp 7).2,(hp 8).1,(hp 8).2,(hp 9).1,(hp 9).2]
  intro z hz
  have hp := enclosed hz (by norm_num)
  simp only [G,D,P5,hv0,hv1,hv2,hv3,hv4,hv5,hv6,hv7,hv8,hv9]
  linarith only [(hp 1).1,(hp 1).2,(hp 2).1,(hp 2).2,(hp 3).1,(hp 3).2,(hp 4).1,(hp 4).2,(hp 5).1,(hp 5).2,(hp 6).1,(hp 6).2,(hp 7).1,(hp 7).2,(hp 8).1,(hp 8).2,(hp 9).1,(hp 9).2,(hp 10).1,(hp 10).2]
end Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23.Nominal

end
end

-- V14NewReachCubic6 47e93aabfbb06548ca820f96e8426f0db489a7d8f25192adbe02d58a0e232645
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23.Nominal
open Central Reference Outer.Debit InlineTransfer
set_option maxHeartbeats 9800000
set_option maxRecDepth 24000
set_option Elab.async false
variable {x y a b L M : ℝ}

theorem low6 (hc : box6 a b) :
    (∫ x in Ioc a b, 44.608583-P6 ((x-40.36966)/10) ∂classical.source) ≤ 0 := by
  let d : Fin 10 → ℝ := ![(-0.0000060495711352),
    (-0.1702380426519496),
    0.0264992477727891,
    (-0.0058146494234988),
    0.001345164148205,
    (-0.000307413994221),
    0.0000694295370737,
    (-0.0000155024649478),
    0,
    0]
  have hv0 : d 0 = (-0.0000060495711352) := rfl
  have hv1 : d 1 = (-0.1702380426519496) := rfl
  have hv2 : d 2 = 0.0264992477727891 := rfl
  have hv3 : d 3 = (-0.0058146494234988) := rfl
  have hv4 : d 4 = 0.001345164148205 := rfl
  have hv5 : d 5 = (-0.000307413994221) := rfl
  have hv6 : d 6 = 0.0000694295370737 := rfl
  have hv7 : d 7 = (-0.0000155024649478) := rfl
  have hv8 : d 8 = 0 := rfl
  have hv9 : d 9 = 0 := rfl
  refine certificate (L:=40.36966) (M:=0.903034) (h:=0.25) (q:=fun y => 44.608583-P6 y) d
    (by unfold P6;fun_prop) hc.1.1 (by linarith only [hc.1.2,hc.2.1])
    (by linarith only [hc.2.2]) (ratio6 hc) (by norm_num) ?_ ?_ ?_
  · have ha : (a-40.36966)/10 ∈ Icc (0:ℝ) 0.000401 :=
      ⟨by linarith only [hc.1.1],by linarith only [hc.1.2]⟩
    generalize (a-40.36966)/10 = z at ha ⊢
    have hp := enclosed ha (by norm_num)
    simp only [G,hv0,hv1,hv2,hv3,hv4,hv5,hv6,hv7,hv8,hv9]
    linarith only [(hp 1).1,(hp 1).2,(hp 2).1,(hp 2).2,(hp 3).1,(hp 3).2,(hp 4).1,(hp 4).2,(hp 5).1,(hp 5).2,(hp 6).1,(hp 6).2,(hp 7).1,(hp 7).2]
  · have hb : (b-40.36966)/10 ∈ Icc (0.813034:ℝ) 0.903034 :=
      ⟨by linarith only [hc.2.1],by linarith only [hc.2.2]⟩
    generalize (b-40.36966)/10 = z at hb ⊢
    have hp := enclosed hb (by norm_num)
    simp only [G,hv0,hv1,hv2,hv3,hv4,hv5,hv6,hv7,hv8,hv9]
    linarith only [(hp 1).1,(hp 1).2,(hp 2).1,(hp 2).2,(hp 3).1,(hp 3).2,(hp 4).1,(hp 4).2,(hp 5).1,(hp 5).2,(hp 6).1,(hp 6).2,(hp 7).1,(hp 7).2]
  intro z hz
  have hp := enclosed hz (by norm_num)
  simp only [G,D,P6,hv0,hv1,hv2,hv3,hv4,hv5,hv6,hv7,hv8,hv9]
  linarith only [(hp 1).1,(hp 1).2,(hp 2).1,(hp 2).2,(hp 3).1,(hp 3).2,(hp 4).1,(hp 4).2,(hp 5).1,(hp 5).2,(hp 6).1,(hp 6).2,(hp 7).1,(hp 7).2,(hp 8).1,(hp 8).2]

theorem high6 (hc : box6 a b) :
    (∫ x in Ioc a b, P6 ((x-40.36966)/10)-44.608726 ∂classical.source) ≤ 0 := by
  let d : Fin 10 → ℝ := ![(-0.0000751048972567),
    0.1702575713333641,
    (-0.0265038834637827),
    0.005815735496148,
    (-0.0013454154008401),
    0.000307471413664,
    (-0.0000694425052711),
    0.0000155053605314,
    0,
    0]
  have hv0 : d 0 = (-0.0000751048972567) := rfl
  have hv1 : d 1 = 0.1702575713333641 := rfl
  have hv2 : d 2 = (-0.0265038834637827) := rfl
  have hv3 : d 3 = 0.005815735496148 := rfl
  have hv4 : d 4 = (-0.0013454154008401) := rfl
  have hv5 : d 5 = 0.000307471413664 := rfl
  have hv6 : d 6 = (-0.0000694425052711) := rfl
  have hv7 : d 7 = 0.0000155053605314 := rfl
  have hv8 : d 8 = 0 := rfl
  have hv9 : d 9 = 0 := rfl
  refine certificate (L:=40.36966) (M:=0.903034) (h:=0.25) (q:=fun y => P6 y-44.608726) d
    (by unfold P6;fun_prop) hc.1.1 (by linarith only [hc.1.2,hc.2.1])
    (by linarith only [hc.2.2]) (ratio6 hc) (by norm_num) ?_ ?_ ?_
  · have ha : (a-40.36966)/10 ∈ Icc (0:ℝ) 0.000401 :=
      ⟨by linarith only [hc.1.1],by linarith only [hc.1.2]⟩
    generalize (a-40.36966)/10 = z at ha ⊢
    have hp := enclosed ha (by norm_num)
    simp only [G,hv0,hv1,hv2,hv3,hv4,hv5,hv6,hv7,hv8,hv9]
    linarith only [(hp 1).1,(hp 1).2,(hp 2).1,(hp 2).2,(hp 3).1,(hp 3).2,(hp 4).1,(hp 4).2,(hp 5).1,(hp 5).2,(hp 6).1,(hp 6).2,(hp 7).1,(hp 7).2]
  · have hb : (b-40.36966)/10 ∈ Icc (0.813034:ℝ) 0.903034 :=
      ⟨by linarith only [hc.2.1],by linarith only [hc.2.2]⟩
    generalize (b-40.36966)/10 = z at hb ⊢
    have hp := enclosed hb (by norm_num)
    simp only [G,hv0,hv1,hv2,hv3,hv4,hv5,hv6,hv7,hv8,hv9]
    linarith only [(hp 1).1,(hp 1).2,(hp 2).1,(hp 2).2,(hp 3).1,(hp 3).2,(hp 4).1,(hp 4).2,(hp 5).1,(hp 5).2,(hp 6).1,(hp 6).2,(hp 7).1,(hp 7).2]
  intro z hz
  have hp := enclosed hz (by norm_num)
  simp only [G,D,P6,hv0,hv1,hv2,hv3,hv4,hv5,hv6,hv7,hv8,hv9]
  linarith only [(hp 1).1,(hp 1).2,(hp 2).1,(hp 2).2,(hp 3).1,(hp 3).2,(hp 4).1,(hp 4).2,(hp 5).1,(hp 5).2,(hp 6).1,(hp 6).2,(hp 7).1,(hp 7).2,(hp 8).1,(hp 8).2]

theorem square6 (hc : box6 a b) :
    (∫ x in Ioc a b, (P6 ((x-40.36966)/10)-44.609)^2-0.017035^2 ∂classical.source) ≤ 0 := by
  let d : Fin 10 → ℝ := ![(-0.0000013026806305),
    (-0.0001607903921286),
    0.0475269956104509,
    (-0.0033649397198412),
    0.0008764008781038,
    (-0.0002182957946672),
    0.0000495573069934,
    (-0.0000110653253205),
    0.0000024434824477,
    0]
  have hv0 : d 0 = (-0.0000013026806305) := rfl
  have hv1 : d 1 = (-0.0001607903921286) := rfl
  have hv2 : d 2 = 0.0475269956104509 := rfl
  have hv3 : d 3 = (-0.0033649397198412) := rfl
  have hv4 : d 4 = 0.0008764008781038 := rfl
  have hv5 : d 5 = (-0.0002182957946672) := rfl
  have hv6 : d 6 = 0.0000495573069934 := rfl
  have hv7 : d 7 = (-0.0000110653253205) := rfl
  have hv8 : d 8 = 0.0000024434824477 := rfl
  have hv9 : d 9 = 0 := rfl
  refine certificate (L:=40.36966) (M:=0.903034) (h:=0) (q:=fun y => (P6 y-44.609)^2-0.017035^2) d
    (by unfold P6;fun_prop) hc.1.1 (by linarith only [hc.1.2,hc.2.1])
    (by linarith only [hc.2.2]) (ratio6 hc) (by norm_num) ?_ ?_ ?_
  · have ha : (a-40.36966)/10 ∈ Icc (0:ℝ) 0.000401 :=
      ⟨by linarith only [hc.1.1],by linarith only [hc.1.2]⟩
    generalize (a-40.36966)/10 = z at ha ⊢
    have hp := enclosed ha (by norm_num)
    simp only [G,hv0,hv1,hv2,hv3,hv4,hv5,hv6,hv7,hv8,hv9]
    linarith only [(hp 1).1,(hp 1).2,(hp 2).1,(hp 2).2,(hp 3).1,(hp 3).2,(hp 4).1,(hp 4).2,(hp 5).1,(hp 5).2,(hp 6).1,(hp 6).2,(hp 7).1,(hp 7).2,(hp 8).1,(hp 8).2]
  · have hb : (b-40.36966)/10 ∈ Icc (0.813034:ℝ) 0.903034 :=
      ⟨by linarith only [hc.2.1],by linarith only [hc.2.2]⟩
    generalize (b-40.36966)/10 = z at hb ⊢
    have hp := enclosed hb (by norm_num)
    simp only [G,hv0,hv1,hv2,hv3,hv4,hv5,hv6,hv7,hv8,hv9]
    linarith only [(hp 1).1,(hp 1).2,(hp 2).1,(hp 2).2,(hp 3).1,(hp 3).2,(hp 4).1,(hp 4).2,(hp 5).1,(hp 5).2,(hp 6).1,(hp 6).2,(hp 7).1,(hp 7).2,(hp 8).1,(hp 8).2]
  intro z hz
  have hp := enclosed hz (by norm_num)
  simp only [G,D,P6,hv0,hv1,hv2,hv3,hv4,hv5,hv6,hv7,hv8,hv9]
  linarith only [(hp 1).1,(hp 1).2,(hp 2).1,(hp 2).2,(hp 3).1,(hp 3).2,(hp 4).1,(hp 4).2,(hp 5).1,(hp 5).2,(hp 6).1,(hp 6).2,(hp 7).1,(hp 7).2,(hp 8).1,(hp 8).2,(hp 9).1,(hp 9).2]
end Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23.Nominal

end
end

-- V14NewReachApprox a1981b7b7b7936449867f51b6c64df7c40177a4c33aab91c9aff4c7d9827a2a7
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23.Nominal
open Central Reference Outer.Debit InlineTransfer
set_option maxHeartbeats 9800000
set_option maxRecDepth 24000
set_option Elab.async false
variable {x y a b L M : ℝ}

open InlineTransfer.Rebase
def fee (n : ℕ) (cs : List ℝ) : ℝ :=
  match cs with
  | [] => 0
  | c :: ds => 1.05^n*|c|+fee (n+1) ds

theorem tail_bound {z : ℝ} (hz : |z| ≤ 1.001) (n : ℕ) (cs : List ℝ) :
    |Outer.evaluate z id n cs| ≤ fee n cs := by
  induction cs generalizing n with
  | nil => simp [fee,Outer.evaluate]
  | cons c ds ih =>
    rw [fee,Outer.evaluate]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih _))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (Speed.ellipse_upper hz n) (abs_nonneg _)

theorem close5 (hx : x ∈ Icc (31.972085:ℝ) 40.37367) :
    |continued94 pc5 x-P5 ((x-31.972085)/10)| ≤ 0.00000295 := by
  let z := (2*x-31.97209689073854789322790687444085-40.37166311092356640315780129706419)/(40.37166311092356640315780129706419-31.97209689073854789322790687444085)
  have hz : |z| ≤ 1.001 := by
    unfold z
    norm_num
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2]
  have ht : |Outer.evaluate z id 4 (pc5.2.2.drop 4)| ≤ 0.0000029 :=
    (tail_bound hz 4 _).trans (by norm_num [pc5,fee,abs_div])
  have he (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      let w := (2*(31.972085+10*y)-31.97209689073854789322790687444085-40.37166311092356640315780129706419)/(40.37166311092356640315780129706419-31.97209689073854789322790687444085)
      |36.00574363994709477754104366676265+w*0.1298637557309332592816961979884593+(2*w*w-1)*0.001830297268288808130325537634792388+(2*w*(2*w*w-1)-w)*(-0.00001457064536110337634273416129884803)-P5 y| ≤ 1e-8 := by
    intro w
    have hp := enclosed hy (by norm_num)
    unfold w P5
    rw [abs_le]
    norm_num
    constructor <;> linarith only [hy.1,hy.2,(hp 2).1,(hp 2).2,(hp 3).1,(hp 3).2]
  have hg := he ((x-31.972085)/10) ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  rw [show 31.972085+10*((x-31.972085)/10)=x by ring] at hg
  change |1*36.00574363994709477754104366676265+(z*0.1298637557309332592816961979884593+((2*z*z-1)*0.001830297268288808130325537634792388+
    ((2*z*(2*z*z-1)-z)*(-0.00001457064536110337634273416129884803)+Outer.evaluate z id 4 (pc5.2.2.drop 4))))-P5 ((x-31.972085)/10)| ≤ _
  have hh : |36.00574363994709477754104366676265+z*0.1298637557309332592816961979884593+(2*z*z-1)*0.001830297268288808130325537634792388+
      (2*z*(2*z*z-1)-z)*(-0.00001457064536110337634273416129884803)-P5 ((x-31.972085)/10)| ≤ 1e-8 := hg
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp hh).1,(abs_le.mp hh).2]

theorem close6 (hx : x ∈ Icc (40.36966:ℝ) 49.4) :
    |continued94 pc6 x-P6 ((x-40.36966)/10)| ≤ 0.000005 := by
  let z := (2*x-40.37166311092356640315780129706419-49.44008405355392217651374294343535)/(49.44008405355392217651374294343535-40.37166311092356640315780129706419)
  have hz : |z| ≤ 1.001 := by
    unfold z
    norm_num
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2]
  have ht : |Outer.evaluate z id 4 (pc6.2.2.drop 4)| ≤ 0.0000049 :=
    (tail_bound hz 4 _).trans (by norm_num [pc6,fee,abs_div])
  have he (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      let w := (2*(40.36966+10*y)-40.37166311092356640315780129706419-49.44008405355392217651374294343535)/(49.44008405355392217651374294343535-40.37166311092356640315780129706419)
      |44.72579195747865266485456138841848+w*0.1365053720575645122086782960215997+(2*w*w-1)*0.002327841397091410871702194616710217+(2*w*(2*w*w-1)-w)*(-0.00001566586193050308674481166341695410)-P6 y| ≤ 1e-8 := by
    intro w
    have hp := enclosed hy (by norm_num)
    unfold w P6
    rw [abs_le]
    norm_num
    constructor <;> linarith only [hy.1,hy.2,(hp 2).1,(hp 2).2,(hp 3).1,(hp 3).2]
  have hg := he ((x-40.36966)/10) ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  rw [show 40.36966+10*((x-40.36966)/10)=x by ring] at hg
  change |1*44.72579195747865266485456138841848+(z*0.1365053720575645122086782960215997+((2*z*z-1)*0.002327841397091410871702194616710217+
    ((2*z*(2*z*z-1)-z)*(-0.00001566586193050308674481166341695410)+Outer.evaluate z id 4 (pc6.2.2.drop 4))))-P6 ((x-40.36966)/10)| ≤ _
  have hh : |44.72579195747865266485456138841848+z*0.1365053720575645122086782960215997+(2*z*z-1)*0.002327841397091410871702194616710217+
      (2*z*(2*z*z-1)-z)*(-0.00001566586193050308674481166341695410)-P6 ((x-40.36966)/10)| ≤ 1e-8 := hg
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp hh).1,(abs_le.mp hh).2]
end Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23.Nominal

end
end

-- V14NewReachTable 2009ee49ad8238de684bd4d05cb044f282027b2a257f39192007aada37618211
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23
open Central Reference Outer.Debit InlineTransfer Rebase
set_option maxHeartbeats 9800000
set_option maxRecDepth 24000
set_option Elab.async false
variable {a b θ r : ℝ} {T : ℝ → ℝ} {c : Outer.Rows.Thirteen.Cut → ℝ} {u : Bool → ℝ}
namespace Nominal

theorem row5 (hc : box5 a b) :
    (∫ x, continued94 pc5 x ∂segment a b) ∈ Icc (35.899735:ℝ) 35.899771 ∧
    Real.sqrt (∫ x, (continued94 pc5 x-35.9)^2 ∂segment a b) < 0.02182 := by
  have hh : Positive a b := by
    have hl : a ∈ Icc (31.9720:ℝ) 31.9722 := Icc_subset_Icc (by norm_num) (by norm_num) hc.1
    have hr : b ∈ Icc (40.3696:ℝ) 40.3738 := Icc_subset_Icc (by norm_num) (by norm_num) hc.2
    exact lt_of_lt_of_le (by norm_num) (two_cells hl hr).1
  have hp : Continuous (fun x => P5 ((x-31.972085)/10)) := by unfold P5;fun_prop
  have hs := stats hh hp (t:=0.021817) (by norm_num) (low5 hc) (high5 hc) (square5 hc)
  have he := hs.uniform hh hp (nominal_cont pc5) (e:=0.00000295) (by norm_num)
    (fun _ hy => close5 ⟨hc.1.1.trans hy.1.le,hy.2.le.trans hc.2.2⟩)
  refine ⟨Icc_subset_Icc (by norm_num) (by norm_num) he.1, he.2.trans_lt (by norm_num)⟩

theorem row6 (hc : box6 a b) :
    (∫ x, continued94 pc6 x ∂segment a b) ∈ Icc (44.608578:ℝ) 44.608731 ∧
    Real.sqrt (∫ x, (continued94 pc6 x-44.609)^2 ∂segment a b) ≤ 0.01704 := by
  have hh : Positive a b := by
    have hm : Antitone (fun t => classical.source.real (Ici t)) :=
      fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)
    unfold Positive
    rw [subtract_mass (by linarith only [hc.1.2,hc.2.1] : a ≤ b)]
    linarith only [hm (show a ≤ 40.3738 by linarith only [hc.1.2]),tail_floors.2,
      hm hc.2.1,cutoff_tail]
  have hp : Continuous (fun x => P6 ((x-40.36966)/10)) := by unfold P6;fun_prop
  have hs := stats hh hp (t:=0.017035) (by norm_num) (low6 hc) (high6 hc) (square6 hc)
  have he := hs.uniform hh hp (nominal_cont pc6) (e:=0.000005) (by norm_num)
    (fun _ hy => close6 ⟨hc.1.1.trans hy.1.le,hy.2.le.trans hc.2.2⟩)
  refine ⟨Icc_subset_Icc (by norm_num) (by norm_num) he.1,he.2.trans (by norm_num)⟩
end Nominal
open Nominal

def meanOf (ν : Measure ℝ) (T : ℝ → ℝ) := ∫ x, T x ∂ν
def varOf (ν : Measure ℝ) (T : ℝ → ℝ) := ∫ x, (T x-meanOf ν T)^2 ∂ν

theorem Compared.packet_five (d : Compared T θ c u) (ht : T ∈ classical.canonical) (s : Bool) :
    let ν := segment (previous s c) (position s c)
    meanOf ν (orient s T) ∈ Icc (35.899665:ℝ) 35.899841 ∧ varOf ν (orient s T) ≤ 0.000480 := by
  have h : Positive (previous s c) (position s c) :=
    lt_of_lt_of_le (by norm_num) (d.packet_masses s (r:=48.5) le_rfl).1.1
  have hs : Statistics (previous s c) (position s c) (continued94 pc5)
      35.9 35.899735 35.899771 0.02182 := by
    have hh := row5 (d.geography s).2.2
    exact ⟨hh.1,hh.2.le⟩
  have hm := hs.approx h (h.lp (nominal_cont _)) (h.signal ht s) (d.fifth_rms ht s).2.le
  exact ⟨Icc_subset_Icc (by norm_num) (by norm_num) hm.1,
    (hm.variance h (h.signal ht s)).trans (by norm_num)⟩

theorem Compared.packet_six (d : Compared T θ c u) (ht : T ∈ classical.canonical)
    (s : Bool) (hr : r ∈ Icc (48.5:ℝ) 49.4)
    (hpre : ∀ x ∈ Ioo (48.5:ℝ) r, orient s T x ∈ Icc 44.49 45.20) :
    let ν := segment (position s c) r
    meanOf ν (orient s T) ∈ Icc (44.599316:ℝ) 44.617993 ∧ varOf ν (orient s T) ≤ 0.000692 := by
  have h : Positive (position s c) r := lt_of_lt_of_le (by norm_num) (d.packet_masses s hr.1).2
  have hs : Statistics (position s c) r (continued94 pc6) 44.609 44.608578 44.608731 0.01704 :=
    row6 ⟨(d.geography s).2.2.2,hr⟩
  have hm := hs.approx h (h.lp (nominal_cont _)) (h.signal ht s) (d.sixth_rms ht s hr hpre).le
  exact ⟨Icc_subset_Icc (by norm_num) (by norm_num) hm.1,
    (hm.variance h (h.signal ht s)).trans (by norm_num)⟩

theorem Compared.e76 (d : Compared T θ c u) (ht : T ∈ classical.canonical)
    (s : Bool) (hr : r ∈ Icc (48.5:ℝ) 49.4)
    (hpre : ∀ x ∈ Ioo (position s c) r, orient s T x ∈ Icc (u s) (u s+0.50)) :
    let ν₅ := segment (previous s c) (position s c)
    let ν₆ := segment (position s c) r
    meanOf ν₅ (orient s T) ∈ Icc (35.89845:ℝ) 35.90105 ∧ varOf ν₅ (orient s T) ≤ 0.00055 ∧
    meanOf ν₆ (orient s T) ∈ Icc (44.598:ℝ) 44.621 ∧ varOf ν₆ (orient s T) ≤ 0.0008 ∧
      ∀ x ∈ Ioo (position s c) r, orient s T x-meanOf ν₆ (orient s T) ∈ Icc (-0.23:ℝ) 0.61 := by
  have hu := (d.ends s).2
  have h₆ := d.packet_six ht s hr (fun x hx => Icc_subset_Icc hu.1
    (by linarith only [hu.2]) (hpre x ⟨by linarith only [hx.1,(d.geography s).2.2.2.2],hx.2⟩))
  have h₅ := d.packet_five ht s
  refine ⟨Icc_subset_Icc (by norm_num) (by norm_num) h₅.1, h₅.2.trans (by norm_num),
    Icc_subset_Icc (by norm_num) (by norm_num) h₆.1, h₆.2.trans (by norm_num),?_⟩
  intro x hx
  constructor <;> linarith only [h₆.1.1,h₆.1.2,hu.1,hu.2,(hpre x hx).1,(hpre x hx).2]

end Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23

end
end

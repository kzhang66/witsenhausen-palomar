/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14SavingOuterConditions

@[expose] public section

/-! ### V14CP45Trace -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {a q u : ℝ}

/-- A low-risk optimizer strictly beyond the near trace must lie to the
right of the cut. Its basin's center cannot lie on the near branch. -/
theorem forward_of_low (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u)
    (hv : R (p.fit T) u < 0.35) : a+q < u := by
  letI : IsProbabilityMeasure (p.source.map T) :=
    (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hf := Local.Low.actual ht
  obtain ⟨b,hb,hu⟩ := hf.owner hv
  have hrad := (hf.radius hb hu).trans reach_bounds.2
  have hL := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp [sideValue] at hL
  have hlt : leftSignal T (a+q) < b := by
    linarith only [hL.2.2.1, hc.spread,(abs_lt.mp hrad).2]
  have hp := Remote.canonical_policy ht
  have hop := hp.opt b
  rw [show p.k^2=0.04 by rw [hk]; norm_num] at hop
  have hw := wins_every (post_cont _) (post_mono _) (by have := p.hs;positivity)
    hp.recv hb hop
  have hbr : a+q < b := by
    refine lt_of_not_ge ?_
    intro h
    rcases h.eq_or_lt with he | he
    · rw [he] at hb
      have hw' := wins_every (post_cont _) (post_mono _) (by have := p.hs;positivity)
        hp.recv hb hL.1
      linarith only [hw',hlt,he]
    have hle := Wits.ordered (by norm_num) he hop hL.1
    linarith only [hle,hw,hlt]
  refine lt_of_not_ge ?_
  intro h
  have hbb : b ∈ basin (R (p.fit T)) b := mem_connectedComponentIn hb.1
  have he := (hf.grad b) hu hbb (h.trans_lt hbr)
  linarith only [he,h,hb.2,Wits.stationary hc.chosen (hf.diff u).hasDerivAt]

theorem low_is_last (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u)
    (hv : R (p.fit T) u < 0.35) :
    T (a+q) = u ∧ deriv (R (p.fit T)) u < 0 ∧
      ∀ v, Wits.Opt 0.04 (R (p.fit T)) (a+q) v → v ≤ u := by
  have hf := forward_of_low ht hk ho hc hv
  obtain ⟨h₁,h₂⟩ := Saving.trace_from_min ht (by rw [hk];norm_num) hc.chosen hf hv
  exact ⟨h₁,by linarith only [hf,Wits.stationary hc.chosen ((Local.Low.actual ht).diff u).hasDerivAt],h₂⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/-! ### V14GainKnot -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
set_option Elab.async false
variable {d a x V : ℝ} {i j : ℕ} {next : Bool}

/-- Select a lower table from the nonnegative binary overlap, with a
large fixed multiplier. The small allowance pays for integer rounding. -/
def price (d e : ℝ) := 0.04*e*(2*d+e)
def costs (V d : ℝ) (j : ℕ) : ℤ :=
  max 0 ⌊(price d (step j)-V-0.0000001)*10^9⌋

theorem valid (next : Bool) (hV : V ≤ 1.6) (d D : ℝ) :
    ∀ j < 800, ∃ t > 0, (costs V d j : ℝ)/10^9 ≤ entryFloor next V d D t j := by
  intro j _
  refine ⟨1000000000,by norm_num,?_⟩
  apply le_trans _ (show savedLower V d 1000000000 j ≤
      entryFloor next V d D 1000000000 j from by
    unfold entryFloor
    split
    · exact le_max_left _ _
    exact le_rfl)
  rw [costs,Int.cast_max,Int.cast_zero,←max_div_div_right (by positivity),zero_div]
  apply max_le
  · apply le_max_of_le_right
    split
    · exact le_max_left _ _
    exact le_rfl
  apply le_max_of_le_left
  have hx := mul_nonneg (sq_nonneg (step j))
    (short_lower (by norm_num : (0:ℝ) < 1000000000) (step (j+1))).1
  have hi := Int.floor_le ((price d (step j)-V-0.0000001)*10^9)
  unfold price at hi ⊢
  unfold harmonicCell
  linarith only [hx,hi,hV]

theorem lower (V d : ℝ) (j : ℕ) :
    price d (step j) - V - 0.000001 ≤ (costs V d j : ℝ)/10^9 := by
  have hh := Int.lt_floor_add_one ((price d (step j)-V-0.0000001)*10^9)
  rw [costs,Int.cast_max]
  have he := le_max_right ((0:ℤ):ℝ) ((⌊(price d (step j)-V-0.0000001)*10^9⌋ : ℤ):ℝ)
  linarith only [hh,he]

def bound (a d x : ℝ) := 0.08*(a+0.01)*x + 0.04*rightPiece (d+a) x

theorem square (x u y : ℝ) (hy : 0 ≤ y) :
    0.08*x*y - 0.04*y*(2*u+y) ≤ 0.04*rightPiece u x := by
  unfold rightPiece
  rcases le_total x u with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [mul_nonneg (sub_nonneg.mpr h) hy,sq_nonneg y]
  rw [max_eq_left (sub_nonneg.mpr h)]
  linarith only [sq_nonneg (x-u-y)]

theorem score_bound (hx : 0 ≤ Saving.knot i) (hv : V+0.000001 ≤ price d a) (j : ℕ) :
    (Saving.score (costs V d) i j : ℝ)/10^9 ≤ bound a d (Saving.knot i) := by
  have he : step (j+1) = step j + 0.01 := by unfold step;push_cast;ring
  rw [scale_score,he,bound]
  rcases le_total (step j) a with h|h
  · have h₀ : 0 ≤ (costs V d j:ℝ)/10^9 :=
      div_nonneg (Int.cast_nonneg (le_max_left _ _)) (by positivity)
    have hh : 0 ≤ rightPiece (d+a) (Saving.knot i) := sq_nonneg _
    linarith only [h₀,hh,mul_nonneg hx (sub_nonneg.mpr h)]
  have hh := lower V d j
  have hs := square (Saving.knot i) (d+a) (step j-a) (sub_nonneg.mpr h)
  unfold price at hv hh
  linarith only [hv,hh,hs]

theorem far_bound (hx : 0 ≤ x) (ha : a ≤ 8) (hv : V+0.000001 ≤ price d a) :
    Saving.far V d x ≤ bound a d x := by
  have hh := square x (d+a) (8-a) (sub_nonneg.mpr ha)
  unfold price at hv
  unfold Saving.far bound
  rcases le_total x (d+8) with h|h
  · rw [max_eq_left (by linarith only [h] : 0 ≤ d+8-x)]
    linarith only [hh,hv,hx]
  rw [max_eq_right (by linarith only [h] : d+8-x ≤ 0),rightPiece,
    max_eq_left (by linarith only [h,ha] : 0 ≤ x-(d+a))]
  linarith only [hv,hx]

theorem knot_bound (next : Bool) (ha : 0 ≤ a) (ha' : a ≤ 8)
    (hv : V+0.000001 ≤ price d a) (i : ℕ) :
    savedCeil next V d (costs V d) i ≤ bound a d (Saving.knot i) := by
  have hx : 0 ≤ Saving.knot i := by unfold Saving.knot;positivity
  have hh : (winningScore (costs V d) i:ℝ)/10^9 ≤ bound a d (Saving.knot i) := by
    rw [winningScore,Int.cast_max,Int.cast_zero,←max_div_div_right (by positivity),zero_div]
    exact max_le (by unfold bound rightPiece;positivity) (score_bound hx hv _)
  have he := max_le hh (far_bound hx ha' hv)
  unfold savedCeil
  dsimp only
  split
  · exact (min_le_left _ _).trans he
  exact he

end Wits.Gaussian.V14.Geo.OuterTrial.Gain
end
end

/-! ### V14SavingOuterSweep -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 3000000
variable {p : Parameters} {T f : ℝ → ℝ} {r a q u m L β ξ c : ℝ} {s i j k : ℕ}

/-- Use the cell on the right at 20 and 25. At 41 use the last cell. -/
theorem center_grid_bands (ha : 10 ≤ a) (hu : a ≤ 41) :
    ∃ s : ℕ, s < 124 ∧ a ∈ Icc (centerLo s) (centerHi s) ∧
      (s < 40 ↔ a < 20) ∧ (s < 60 ↔ a < 25) := by
  by_cases he : a=20
  · subst a
    exact ⟨40,by norm_num [centerLo,centerHi]⟩
  obtain ⟨s,hs,hg,hh⟩ := center_grid ha hu
  refine ⟨s,hs,hg,?_,hh⟩
  unfold centerHi centerLo at hg
  constructor
  · intro hx
    have hh' : (s:ℝ) ≤ 39 := by exact_mod_cast (show s ≤ 39 by omega)
    exact lt_of_le_of_ne (by linarith only [hg.2,hh']) he
  intro hx
  exact_mod_cast (show (s:ℝ) < 40 by linarith only [hg.1,hx])

/-- Exactly the three early rows, the single middle row, and the late row. -/
inductive RowCode (s : ℕ) : ℝ → ℝ → ℝ → ℝ → ℝ → Prop
  | short (h : s < 40) : RowCode s 1.9 2.7 0.125 0.25 0.26
  | medium (h : s < 40) : RowCode s 2.7 3.65 0.175 0.15 0.35
  | long (h : s < 40) : RowCode s 3.65 (maxLength (centerHi s)) 0.25 0 0.46
  | middle (h : 40 ≤ s) (h' : s < 60) : RowCode s 1.9 (maxLength (centerHi s)) 0.15 0 0.46
  | late (h : 60 ≤ s) : RowCode s 2.5 (maxLength (centerHi s)) 0.20 0 0.46

theorem row_code (hb : Bands a (a-r) (centerHi s) m L β ξ c)
    (h₁ : s < 40 ↔ a < 20) (h₂ : s < 60 ↔ a < 25) :
    RowCode s m L β ξ c := by
  have hw := hb.weight
  rcases hb.code with ⟨rfl,rfl,rfl,rfl,h⟩|⟨rfl,rfl,rfl,rfl,h⟩|⟨h,rfl,rfl,rfl⟩
  · have hh : β=0.125 := by
      rcases hw with ⟨_,(⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩)⟩|⟨_,_,_,_⟩|⟨_,_,_⟩ <;> linarith
    rw [hh]
    exact .short (h₁.mpr h)
  · have hh : β=0.175 := by
      rcases hw with ⟨_,(⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩)⟩|⟨_,_,_,_⟩|⟨_,_,_⟩ <;> linarith
    rw [hh]
    exact .medium (h₁.mpr h)
  rcases h with ⟨rfl,he⟩|⟨_,he⟩
  · have hh : β=0.25 := by
      rcases hw with ⟨_,(⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩)⟩|⟨_,_,_,_⟩|⟨_,_,_⟩ <;> linarith
    rw [hh]
    exact .long (h₁.mpr he)
  rcases hw with ⟨hh,_⟩|⟨_,hh,rfl,rfl⟩|⟨hh,rfl,rfl⟩
  · exact (not_lt.mpr he hh).elim
  · exact .middle (le_of_not_gt (fun h => not_lt.mpr he (h₁.mp h))) (h₂.mpr hh)
  exact .late (le_of_not_gt (fun h => not_lt.mpr hh (h₂.mp h)))

/-- The numerical hypotheses. No optimal-strategy quantifiers,
    arbitrary branch-count assumption, or first-pass use of improved savings.
    At pass two one may reuse the first pass on the *same* cell. -/
def Sweep (p : Parameters) (next : Bool) : Prop :=
  ∀ (s i j k : ℕ) (m L β ξ c y w : ℝ), RowCode s m L β ξ c →
    Necessary p next s i j k m L β ξ c y w →
    (next → TestOne i j k) →
    if next then TestTwo s i j k else TestOne i j k

theorem exterior_of_sweeps (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (h₁ : Sweep p false) (h₂ : Sweep p true) :
    ExteriorTests T (R (p.fit T)) r a := by
  have hk' : p.k^2=0.04 := by rw [hk]; norm_num
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [hi.first] : 10 ≤ a) ha
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have row := row_code hb h₄ h₆
  refine ⟨Calc.limit_verified ht hk hp hi ha,?_,?_⟩
  · intro L q hq hq' hu hr hd u hc
    have ho := candidate_reach ht hk' hi hu hr hd
    have hq'' := hq'.trans_le hu
    obtain ⟨i,j,k,hh,hg,_⟩ := every_candidate hc hi.risk hq hq''
    have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hq'' hc hh
      (next:=false) (by simp)
    exact passes hh hg (h₁ _ _ _ _ _ _ _ _ _ _ _ row hn (by simp))
  intro L q hq hq' hu hr hd hf _
  have ho := candidate_reach ht hk' hi hu hr hd
  have hq'' := hq'.trans_le hu
  have hc := actual_candidate ht hk' hi hr hd
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hq''
  have hn (next : Bool) := necessary (next:=next) ht hp hk hi ho hs he hb h₆ hm hq hq'' hc hh
  have hf₁ : TestOne i j k :=
    h₁ _ _ _ _ _ _ _ _ _ _ _ row (hn (next:=false) (by simp)) (by simp)
  exact second_pass he hh
    (h₂ _ _ _ _ _ _ _ _ _ _ _ row (hn (next:=true) (fun _ => hf)) (fun _ => hf₁))


/-- The E.5 hypothesis is needed only at incoming centers, not at arbitrary signals. -/
def MarkedIncoming (T f : ℝ → ℝ) : Prop :=
  ∀ r a, IncomingData T f r a → a ≤ 41 → Marked.ThreeBounds f a

theorem advance_of_sweeps (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hm : MarkedIncoming T (R (p.fit T)))
    (hj : ∀ r, JoinTwo T (R (p.fit T)) r)
    (h₁ : Sweep p false) (h₂ : Sweep p true) :
    Advances T (R (p.fit T)) :=
  using_checks ht hp (by rw [hk]; norm_num) hj fun r a hi ha =>
    exterior_of_sweeps ht hp hk hi ha (hm r a hi ha) h₁ h₂

theorem cover_of_sweeps (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hm : MarkedIncoming T (R (p.fit T)))
    (hj : ∀ r, JoinTwo T (R (p.fit T)) r)
    (h₁ : Sweep p false) (h₂ : Sweep p true)
    (hi : IncomingData T (R (p.fit T)) r a) :
    (∃ n ≤ 8, ∃ b, Chain T (R (p.fit T)) n a b ∧ 41 < b) ∧
    (∀ x ∈ Icc a 41, Center (R (p.fit T)) x →
      ∃! z : ℝ × ℝ, Step T (R (p.fit T)) x z.1 z.2) := by
  have hadv := advance_of_sweeps ht hp hk hm hj h₁ h₂
  exact ⟨reaches_41 hadv hi,fun _ hx hc => all_after hadv hi hc hx⟩

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

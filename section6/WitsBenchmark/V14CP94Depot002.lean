/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP94Depot001
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.V14CP94Depot000

@[expose] public section

/- V14NewRapidReal -/
section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near PacketEstimate
set_option maxHeartbeats 16000000
set_option maxRecDepth 38000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {a q r L u : ℝ}

/-- The endpoints 20 and 25 use the right-hand class of RowCode.
Other thresholds below use strict inequalities on a. -/
def JumpLower (a q : ℝ) :=
  2.15 ≤ q ∧ (21.5 < a → 2.30 ≤ q) ∧ (22.5 < a → 2.35 ≤ q) ∧
  (25 ≤ a → 2.50 ≤ q) ∧ (28.5 < a → 2.525 ≤ q)

private theorem p94_16_from_cell {s j : ℕ}
    (he : a ≤ centerHi s) (_hs : 40 ≤ s) (h₆ : s < 60 ↔ a < 25)
    (hj : startJ s ≤ j) (h : node j ≤ q) : JumpLower a q := by
  have base (u : ℕ) (hu : u ≤ j) : (u:ℝ)/40 ≤ q :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hu) (by norm_num : (0:ℝ) ≤ 40)).trans h
  have phase (t : ℕ) (ha : 10+(t:ℝ)/4 < a) : t ≤ s := by
    by_contra! ht
    have hc : (s:ℝ)+1 ≤ t := by exact_mod_cast (show s+1 ≤ t from ht)
    unfold centerHi centerLo at he
    linarith only [ha,hc,he]
  unfold startJ at hj
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact le_trans (by norm_num) (base 86 (by split_ifs at hj <;> omega))
  · intro ha
    have ht := phase 46 (by norm_num;linarith only [ha])
    exact le_trans (by norm_num) (base 92 (by split_ifs at hj <;> omega))
  · intro ha
    have ht := phase 50 (by norm_num;linarith only [ha])
    exact le_trans (by norm_num) (base 94 (by split_ifs at hj <;> omega))
  · intro ha
    have ht : 60 ≤ s := le_of_not_gt (fun hx => not_lt.mpr ha (h₆.mp hx))
    exact le_trans (by norm_num) (base 100 (by split_ifs at hj <;> omega))
  intro ha
  have ht := phase 74 (by norm_num;linarith only [ha])
  exact le_trans (by norm_num) (base 101 (by split_ifs at hj <;> omega))

theorem candidate_distance (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 41)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    JumpLower a q := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [ha.1] : 10 ≤ a) ha.2
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have row := row_code hb h₄ h₆
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hu hc hh (next:=false) (by simp)
  have hj := first_possible (active_cell ht hi.risk hq hc hh hn)
  have hl : 40 ≤ s := le_of_not_gt fun hx => not_lt.mpr ha.1 (h₄.mp hx)
  have hj' : 66 ≤ j := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans hj
  exact p94_16_from_cell he.2 hl h₆ (at_least_startJ hp row hl hj' hn) hh.qCell.1

/-- Direct result for the first departure after each marked incoming center in
[20,41]. No elimination table or assumption about the number of branches. -/
theorem exit_localized (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 41)
    (hm : Marked.ThreeBounds (R (p.fit T)) a) :
    let f := R (p.fit T)
    ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧ NearConclusion f a L ∧
      FirstDeparture f a L q ∧ Reach T f a q ∧ JumpLower a q := by
  obtain ⟨L,q,hq,hq',hu,hr,hd⟩ := Calc.exit_verified ht hk hp hi ha.2
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have ho := candidate_reach ht hk' hi hu hr hd
  have hc := actual_candidate ht hk' hi hr hd
  exact ⟨L,q,hq,hq',hu,hr,hd,ho,
    candidate_distance ht hp hk hi ha hm ho hq (hq'.trans_le hu) hc⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidSecond01 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.RapidCut
open Gain
set_option maxHeartbeats 260000000
set_option maxRecDepth 68000
set_option Elab.async false

theorem wSecond01 : Good ⟨55,26,17,1983024987923776768,129204348063509826,612,378,55,170285527927451418624⟩ := by decide +kernel

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.RapidCut
end

/- V14GateProfileSweep -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Profile
open Finset
set_option maxHeartbeats 5200000
set_option maxRecDepth 25000
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c : ℝ} {next : Bool}

def start (next : Bool) (s i j : ℕ) := max (Sharp.start next s i j) (lower s i j)

def Rest (p : Parameters) (next : Bool) : Prop :=
  ∀ s < 124, ∀ j ∈ Ico (firstJ s) (endJ s), ∀ i ∈ Ico 101 480,
    start next s i j < hi next s i j →
    ∀ (m L β ξ c : ℝ), RowCode s m L β ξ c →
    Covered p next s i j (start next s i j) (hi next s i j) m L β ξ c

theorem removed (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hi : 101 ≤ i) (hj : j ≤ 229) (f : ℕ) :
    Covered p next s i j f (lower s i j) m L β ξ c :=
  solved hp (truncate hp hc hi hj f)

theorem covered_iff (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hi : 101 ≤ i) (hj : j ≤ 229) :
    Covered p next s i j (Sharp.start next s i j) (FineGate.hi next s i j) m L β ξ c ↔
    Covered p next s i j (start next s i j) (FineGate.hi next s i j) m L β ξ c := by
  constructor
  · intro h q hq
    obtain ⟨ha,hb⟩ := mem_Ico.mp hq
    exact h q (mem_Ico.mpr ⟨(le_max_left _ _).trans ha,hb⟩)
  intro h q hq
  obtain ⟨ha,hb⟩ := mem_Ico.mp hq
  rcases lt_or_ge q (lower s i j) with hlt|hge
  · exact removed hp hc hi hj _ q (mem_Ico.mpr ⟨ha,hlt⟩)
  exact h q (mem_Ico.mpr ⟨max_le ha hge,hb⟩)

/-- The equivalence preserves all original parameter rows and both passes. -/
theorem trimmed (hp : p.σ=5) : Sharp.Rest p next ↔ Rest p next := by
  constructor
  · intro h s hs j hj i hi n m L β ξ c hc
    exact (covered_iff hp hc (mem_Ico.mp hi).1 (to_indices hj)).mp
      (h s hs j hj i hi ((le_max_left _ _).trans_lt n) m L β ξ c hc)
  intro h s hs j hj i hi _ m L β ξ c hc
  apply (covered_iff hp hc (mem_Ico.mp hi).1 (to_indices hj)).mpr
  intro k hk
  exact h s hs j hj i hi (lt_of_le_of_lt (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)
    m L β ξ c hc k hk

theorem blocks_iff (hp : p.σ=5) : Blocks p next ↔ Rest p next :=
  (Sharp.trimmed hp).trans (trimmed hp)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Profile
end

/- V14NewRapidEntry -/
section

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Finset
set_option maxHeartbeats 18000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y v : ℝ} {next : Bool}

/-- A jump index lower bound in both passes. The additional geometric
restrictions used to obtain secondJ are available only in pass two. -/
def lowerJ (next : Bool) (s : ℕ) :=
  if next then secondJ s else if s < 40 then firstJ s else max 93 (startJ s)

def Survives (next : Bool) (s i j k : ℕ) (m β : ℝ) :=
  lowerJ next s ≤ j ∧ (s < 40 → i=190 → j=113 → 23 ≤ k) ∧ ¬ Removed s i j k m β ∧
    (WideEnough s m → 93 ≤ j)

theorem lowerJ_le (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hj : j ∈ Ico (firstJ s) (endJ s)) (hi : i ∈ Ico 101 480)
    (hk : k ∈ Ico (Profile.start next s i j) (FineGate.hi next s i j))
    (hn : Necessary p next s i j k m L β ξ c y v) :
    lowerJ next s ≤ j := by
  cases next with
  | false =>
    have hl := (mem_Ico.mp hj).1
    rw [lowerJ,if_neg (by decide : ¬false=true)]
    split
    · exact hl
    have hs : 40 ≤ s := by omega
    have h₆ := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans hl
    exact max_le (over_230 hp hc hs h₆ hn) (at_least_startJ hp hc hs h₆ hn)
  | true =>
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    have h₀ : lo true s i j ≤ Profile.start true s i j :=
      (le_max_left (lo true s i j) (Sharp.cut s i j)).trans
        (le_max_left (Sharp.start true s i j) (Profile.lower s i j))
    have h : firstOK i j k ∧ ¬ secondOK s i j k := ((band_iff s i j k true).mpr
      ⟨hj,hi,mem_Ico.mpr ⟨h₀.trans hl,hu⟩⟩).2
    exact at_least_secondJ hp hc h.1 h.2 hn

theorem survives (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hj : j ∈ Ico (firstJ s) (endJ s)) (hi : i ∈ Ico 101 480)
    (hk : k ∈ Ico (Profile.start next s i j) (FineGate.hi next s i j))
    (hn : Necessary p next s i j k m L β ξ c y v) :
    Survives next s i j k m β := by
  refine ⟨lowerJ_le hp hc hj hi hk hn,?_,fun h => exclude hp hc
    (mem_Ico.mp hi).1 (to_indices hj) h hn,?_⟩
  · rintro hs rfl rfl
    exact le_of_not_gt (fun h => up_to_22 hp hs hc h hn)
  intro hw
  exact wide_over_230 hp hc hw
    ((show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans (mem_Ico.mp hj).1) hn

def Rest (p : Parameters) (next : Bool) :=
  ∀ s < 124, ∀ j ∈ Ico (firstJ s) (endJ s), ∀ i ∈ Ico 101 480,
    Profile.start next s i j < FineGate.hi next s i j →
    ∀ m L β ξ c, RowCode s m L β ξ c →
    ∀ k ∈ Ico (Profile.start next s i j) (FineGate.hi next s i j),
    Survives next s i j k m β → ∀ y v, ¬ Necessary p next s i j k m L β ξ c y v

theorem trimmed (hp : p.σ=5) : Profile.Rest p next ↔ Rest p next := by
  constructor
  · intro h s hs j hj i hi hne m L β ξ c hc k hk _
    exact h s hs j hj i hi hne m L β ξ c hc k hk
  intro h s hs j hj i hi hne m L β ξ c hc k hk y v hn
  exact h s hs j hj i hi hne m L β ξ c hc k hk (survives hp hc hj hi hk hn) y v hn

theorem blocks_iff (hp : p.σ=5) : Blocks p next ↔ Rest p next :=
  (Profile.blocks_iff hp).trans (trimmed hp)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved

noncomputable section

open MeasureTheory ProbabilityTheory Set
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near PacketEstimate
set_option maxHeartbeats 16000000
set_option maxRecDepth 38000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {a q r L u : ℝ}

/-- The endpoints 20 and 25 use the right-hand class of RowCode.
Other thresholds below use strict inequalities on a. -/
def JumpBounds (a q : ℝ) :=
  2.325 ≤ q ∧ (22.5 < a → 2.35 ≤ q) ∧
  (25 ≤ a → 2.50 ≤ q) ∧ (28.5 < a → 2.525 ≤ q)

private theorem p94_19_from_bounds {s j : ℕ}
    (he : a ≤ centerHi s) (h₆ : s < 60 ↔ a < 25)
    (h₉ : 93 ≤ j) (hj : startJ s ≤ j) (h : node j ≤ q) : JumpBounds a q := by
  have base (u : ℕ) (hu : u ≤ j) : (u:ℝ)/40 ≤ q :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hu) (by norm_num : (0:ℝ) ≤ 40)).trans h
  have phase (t : ℕ) (ha : 10+(t:ℝ)/4 < a) : t ≤ s := by
    by_contra! ht
    have hc : (s:ℝ)+1 ≤ t := by exact_mod_cast (show s+1 ≤ t from ht)
    unfold centerHi centerLo at he
    linarith only [ha,hc,he]
  unfold startJ at hj
  refine ⟨?_,?_,?_,?_⟩
  · exact le_trans (by norm_num) (base 93 h₉)
  · intro ha
    have ht := phase 50 (by norm_num;linarith only [ha])
    exact le_trans (by norm_num) (base 94 (by split_ifs at hj <;> omega))
  · intro ha
    have ht : 60 ≤ s := le_of_not_gt (fun hx => not_lt.mpr ha (h₆.mp hx))
    exact le_trans (by norm_num) (base 100 (by split_ifs at hj <;> omega))
  intro ha
  have ht := phase 74 (by norm_num;linarith only [ha])
  exact le_trans (by norm_num) (base 101 (by split_ifs at hj <;> omega))

theorem automatic_marks (hi : IncomingData T (R (p.fit T)) r a)
    (ha : 11.80 < a) : Marked.ThreeBounds (R (p.fit T)) a := by
  exact ⟨fun h => by linarith only [h,ha,le_abs_self a],
    fun h => by linarith only [h,ha,le_abs_self a],fun _ => hi.risk⟩

theorem candidate_bounds (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    JumpBounds a q := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [ha.1] : 10 ≤ a) ha.2
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have row := row_code hb h₄ h₆
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  have hn := necessary ht hp hk hi ho hs he hb h₆ (automatic_marks hi (by linarith only [ha.1])) hq hu hc hh (next:=false) (by simp)
  have hj := first_possible (active_cell ht hi.risk hq hc hh hn)
  have hl : 40 ≤ s := le_of_not_gt fun hx => not_lt.mpr ha.1 (h₄.mp hx)
  have hj' : 66 ≤ j := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans hj
  exact p94_19_from_bounds he.2 h₆ (over_230 hp row hl hj' hn)
    (at_least_startJ hp row hl hj' hn) hh.qCell.1

/-- Direct result for the first departure after each incoming center in
[20,41]. No elimination table or assumption about the number of branches. -/
theorem exit_bounds (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 41) :
    let f := R (p.fit T)
    ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧ NearConclusion f a L ∧
      FirstDeparture f a L q ∧ Reach T f a q ∧ JumpBounds a q := by
  obtain ⟨L,q,hq,hq',hu,hr,hd⟩ := Calc.exit_verified ht hk hp hi ha.2
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have ho := candidate_reach ht hk' hi hu hr hd
  have hc := actual_candidate ht hk' hi hr hd
  exact ⟨L,q,hq,hq',hu,hr,hd,ho,
    candidate_bounds ht hp hk hi ha ho hq (hq'.trans_le hu) hc⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved

open MeasureTheory ProbabilityTheory Set
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near PacketEstimate
set_option maxHeartbeats 19000000
set_option maxRecDepth 38000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u : ℝ}

def GeneralJumpBounds (r a q : ℝ) :=
  1.65 ≤ q ∧ 12.084 < a+q ∧ a+q < 46.75 ∧ (10.45 < a → 12.4 < a+q) ∧
  ((19.25 < a ∨ 16.5 < a ∧ 2.7 < a-r ∨ 14 < a ∧ 3.65 < a-r) → 2.325 ≤ q) ∧
  (20 ≤ a → JumpBounds a q)

theorem general_candidate (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    GeneralJumpBounds r a q := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [hi.first] : 10 ≤ a) ha
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have row := row_code hb h₄ h₆
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hu hc hh (next:=false) (by simp)
  have hj := first_possible (active_cell ht hi.risk hq hc hh hn)
  have hj' : 66 ≤ j := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans hj
  have base (n : ℕ) (hu : n ≤ j) : (n:ℝ)/40 ≤ q :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hu) (by norm_num : (0:ℝ) ≤ 40)).trans hh.qCell.1
  have hb₀ : 1.65 ≤ q := le_trans (by norm_num) (base 66 hj')
  have bound : 12.084 < a+q ∧ (10.45 < a → 12.4 < a+q) := by
    by_cases h : s < 5
    · rw [firstJ,if_pos h] at hj
      have h₀ : 1.95 ≤ q := le_trans (by norm_num) (base 78 hj)
      exact ⟨by linarith only [hi.first,h₀],fun h₁ => by linarith only [h₁,h₀]⟩
    have h₀ := he.1
    have h₁ : (5:ℝ) ≤ s := by exact_mod_cast (show 5 ≤ s by omega)
    unfold centerLo at h₀
    have h₂ : 12.4 < a+q := by linarith only [hb₀,h₀,h₁]
    exact ⟨by linarith only [h₂],fun _ => h₂⟩
  have h₇ : a+q < 46.75 := by linarith only [ha,hu,(goal_bounds a (R (p.fit T) a)).2]
  refine ⟨hb₀,bound.1,h₇,bound.2,?_,fun h => candidate_bounds ht hp hk hi ⟨h,ha⟩ ho hq hu hc⟩
  intro h
  have hs' : WideEnough s m := by
    have h₀ := he.2
    unfold centerHi centerLo at h₀
    by_cases h₁ : 19.25 < a
    · left
      by_contra! h'
      have h₂ : (s:ℝ) ≤ 36 := by exact_mod_cast (show s ≤ 36 by omega)
      linarith only [h₀,h₁,h₂]
    have h₂ := hb.range.2
    have h₃ : 16 ≤ s := by
      by_contra! h'
      have h₄' : (s:ℝ) ≤ 15 := by exact_mod_cast (show s ≤ 15 by omega)
      rcases h with h|h|h
      · exact h₁ h
      · linarith only [h.1,h₀,h₄']
      · linarith only [h.1,h₀,h₄']
    rcases hb.code with ⟨_,hM,_⟩|⟨hm',hM,_⟩|⟨h₅,_⟩
    · rcases h with h|h|h
      · exact (h₁ h).elim
      · linarith only [h.2,h₂,hM]
      · linarith only [h.2,h₂,hM]
    · right;left
      refine ⟨?_,hm'.ge⟩
      by_contra! h'
      have h₄' : (s:ℝ) ≤ 25 := by exact_mod_cast (show s ≤ 25 by omega)
      rcases h with h|h|h
      · exact h₁ h
      · linarith only [h.1,h₀,h₄']
      · linarith only [h.2,h₂,hM]
    rcases h₅ with ⟨hm',_⟩|⟨_,ha'⟩
    · exact Or.inr (Or.inr ⟨h₃,hm'.ge⟩)
    linarith only [ha',h₁]
  exact le_trans (by norm_num) (base 93 (wide_over_230 hp row hs' hj' hn))

theorem general_exit (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (hm : Marked.ThreeBounds (R (p.fit T)) a) :
    let f := R (p.fit T)
    ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧ NearConclusion f a L ∧
      FirstDeparture f a L q ∧ Reach T f a q ∧ GeneralJumpBounds r a q := by
  obtain ⟨L,q,hq,hq',hu,hr,hd⟩ := Calc.exit_verified ht hk hp hi ha
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have ho := candidate_reach ht hk' hi hu hr hd
  have hc := actual_candidate ht hk' hi hr hd
  exact ⟨L,q,hq,hq',hu,hr,hd,ho,
    general_candidate ht hp hk hi ha hm ho hq (hq'.trans_le hu) hc⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near PacketEstimate
variable {p : Parameters} {T : ℝ → ℝ} {r a : ℝ}

theorem unmarked_exit (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Ioc (11.80:ℝ) 41) :
    let f := R (p.fit T)
    ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧ NearConclusion f a L ∧
      FirstDeparture f a L q ∧ Reach T f a q ∧ GeneralJumpBounds r a q :=
  general_exit ht hp hk hi ha.2 (automatic_marks hi ha.1)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near PacketEstimate
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u : ℝ}

/-- Index 60 is used here only to select the weak risk ceiling .22 and
the universal upper index 230. No assumption about the center index or
any marked vertex enters the binary experiment. -/
theorem universal_candidate (ht : T ∈ p.canonical) (hr : R (p.fit T) a < 0.22)
    (hq : 1.2 < q) (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u) : 1.65 ≤ q := by
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hr hq hu
  have hg := price_gate hc hr hq hu hh
  have hh' : capRisk 60 j = 0.22 := by
    norm_num [capRisk,firstCap,centerHi,centerLo,cutCap]
  have cap : capped 60 i j k := by
    apply (capped_exact 60 i j k).mpr
    rw [hh']
    exact (price_test hc hh le_rfl).2.2.2.trans_lt (by grind)
  have hj : j < endJ 60 := by
    have h := hh.offset.2
    change j < 230
    omega
  have active : (j,i,k) ∈ cells 60 true := by
    refine Finset.mem_filter.mpr ⟨?_,hg,cap,fun _ => levy_required ht hr hq hc hh⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hh.offset.1,hj⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hh.signal.1,hg.1⟩,Finset.mem_range.mpr hh.loss⟩⟩
  have hj' : 66 ≤ j := first_possible active
  have h₀ : (66:ℝ) ≤ j := by exact_mod_cast hj'
  have h₁ := hh.qCell.1
  unfold node at h₁
  linarith only [h₀,h₁]

theorem universal_exit (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41) :
    let f := R (p.fit T)
    ∃ L q, 1.65 ≤ q ∧ q < L ∧ L ≤ goal a (f a) ∧ NearConclusion f a L ∧
      FirstDeparture f a L q ∧ Reach T f a q ∧ 11.784 < a+q ∧ a+q < 46.75 ∧
      (10.75 < a → 12.4 < a+q) := by
  obtain ⟨L,q,hq,hq',hu,hr,hd⟩ := Calc.exit_verified ht hk hp hi ha
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have ho := candidate_reach ht hk' hi hu hr hd
  have hc := actual_candidate ht hk' hi hr hd
  have h₀ := universal_candidate ht hi.risk hq (hq'.trans_le hu) hc
  exact ⟨L,q,h₀,hq',hu,hr,hd,ho,by linarith only [hi.first,h₀],
    by linarith only [ha,hq',hu,(goal_bounds a (R (p.fit T) a)).2],
    fun h => by linarith only [h,h₀]⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved

open Wits.Gaussian.V14.Geo.OuterTrial.FineGate
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force
end
end

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP94Depot003
public import WitsBenchmark.V14CP94Depot004
public import WitsBenchmark.V14SavingHShare
public import WitsBenchmark.V14GainAverage

@[expose] public section

/- V14NewRapidJump -/
section

noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Aligned
open GateCount Finset
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y v : ℝ} {next : Bool}

structure Frontier (s : ℕ) (m : ℝ) (j : ℕ) : Prop where
  j70 : s < 40 → (17 ≤ s ∨ 8 ≤ s ∧ 2.7 ≤ m ∨ 2 ≤ s ∧ 3.65 ≤ m) → 70 ≤ j
  j72 : s < 40 → (18 ≤ s ∨ 9 ≤ s ∧ 2.7 ≤ m ∨ 2 ≤ s ∧ 3.65 ≤ m) → 72 ≤ j
  j76 : s < 40 → (20 ≤ s ∨ 10 ≤ s ∧ 2.7 ≤ m ∨ 3 ≤ s ∧ 3.65 ≤ m) → 76 ≤ j
  j82 : s < 40 → (23 ≤ s ∨ 13 ≤ s ∧ 2.7 ≤ m ∨ 6 ≤ s ∧ 3.65 ≤ m) → 82 ≤ j
  j84 : s < 40 → (23 ≤ s ∨ 13 ≤ s ∧ 2.7 ≤ m ∨ 6 ≤ s ∧ 3.65 ≤ m) → 84 ≤ j
  j88 : s < 40 → (27 ≤ s ∨ 16 ≤ s ∧ 2.7 ≤ m ∨ 9 ≤ s ∧ 3.65 ≤ m) → 88 ≤ j
  j90 : s < 40 → (27 ≤ s ∨ 17 ≤ s ∧ 2.7 ≤ m ∨ 9 ≤ s ∧ 3.65 ≤ m) → 90 ≤ j
  j92 : s < 40 → (29 ≤ s ∨ 18 ≤ s ∧ 2.7 ≤ m ∨ 10 ≤ s ∧ 3.65 ≤ m) → 92 ≤ j
  j94 : s < 40 → (30 ≤ s ∨ 20 ≤ s ∧ 2.7 ≤ m ∨ 11 ≤ s ∧ 3.65 ≤ m) → 94 ≤ j
  j96 : s < 40 → (34 ≤ s ∨ 23 ≤ s ∧ 2.7 ≤ m ∨ 14 ≤ s ∧ 3.65 ≤ m) → 96 ≤ j
  j98 : s < 40 → (35 ≤ s ∨ 24 ≤ s ∧ 2.7 ≤ m ∨ 15 ≤ s ∧ 3.65 ≤ m) → 98 ≤ j
  j100 : s < 40 → (39 ≤ s ∨ 27 ≤ s ∧ 2.7 ≤ m ∨ 18 ≤ s ∧ 3.65 ≤ m) → 100 ≤ j
  j101 : s < 60 → (40 ≤ s) → 101 ≤ j
  j102 : s < 60 → (40 ≤ s) → 102 ≤ j
  j103 : s < 60 → (44 ≤ s) → 103 ≤ j
  j105 : s < 60 → (45 ≤ s) → 105 ≤ j
  j107 : s < 60 → (53 ≤ s) → 107 ≤ j
  j113 : (60 ≤ s) → 113 ≤ j
  j114 : (75 ≤ s) → 114 ≤ j

theorem frontier (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hj : 66 ≤ j)
    (hn : Necessary p next s i j k m L β ξ c y v) : Frontier s m j where
  j70 ha hs := past_69 hp hc ha hs hj hn
  j72 ha hs := past_71 hp hc ha hs hj hn
  j76 ha hs := past_75 hp hc ha hs hj hn
  j82 ha hs := past_81 hp hc ha hs hj hn
  j84 ha hs := past_83 hp hc ha hs hj hn
  j88 ha hs := past_87 hp hc ha hs hj hn
  j90 ha hs := past_89 hp hc ha hs hj hn
  j92 ha hs := past_91 hp hc ha hs hj hn
  j94 ha hs := past_93 hp hc ha hs hj hn
  j96 ha hs := past_95 hp hc ha hs hj hn
  j98 ha hs := past_97 hp hc ha hs hj hn
  j100 ha hs := past_99 hp hc ha hs hj hn
  j101 ha hs := past_100 hp hc ha hs hj hn
  j102 ha hs := past_101 hp hc ha hs hj hn
  j103 ha hs := past_102 hp hc ha hs hj hn
  j105 ha hs := past_104 hp hc ha hs hj hn
  j107 ha hs := past_106 hp hc ha hs hj hn
  j113 hs := past_112 hp hc hs hj hn
  j114 hs := past_113 hp hc hs hj hn

def Residual (p : Parameters) (next : Bool) :=
  ∀ s < 124, ∀ j ∈ Ico (firstJ s) (endJ s), ∀ i ∈ Ico 101 480,
    Profile.start next s i j < FineGate.hi next s i j →
    ∀ m L β ξ c, RowCode s m L β ξ c →
    ∀ k ∈ Ico (Profile.start next s i j) (FineGate.hi next s i j),
    Survives next s i j k m β → Corridor next s i j k m → Frontier s m j →
    ∀ y v, ¬ Necessary p next s i j k m L β ξ c y v

theorem remainder_iff (hp : p.σ=5) : Remainder p next ↔ Residual p next := by
  constructor
  · intro h s hs j hj i hi he m L β ξ c hc k hk hr hd _
    exact h s hs j hj i hi he m L β ξ c hc k hk hr hd
  intro h s hs j hj i hi he m L β ξ c hc k hk hr hd y v hn
  have h₆ := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans (mem_Ico.mp hj).1
  exact h s hs j hj i hi he m L β ξ c hc k hk hr hd (frontier hp hc h₆ hn) y v hn

theorem blocks_iff (hp : p.σ=5) : Blocks p next ↔ Residual p next :=
  (blocks_iff_remainder hp).trans (remainder_iff hp)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Aligned

open MeasureTheory ProbabilityTheory Set
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Aligned
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near PacketEstimate
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s j : ℕ} {r a q u m M β ξ c : ℝ}

structure Distance (r a q : ℝ) : Prop where
  q70 : (14.25 < a ∨ 12 < a ∧ 2.7 < a-r ∨ 10.5 < a ∧ 3.65 < a-r) → 1.75 ≤ q
  q72 : (14.5 < a ∨ 12.25 < a ∧ 2.7 < a-r ∨ 10.5 < a ∧ 3.65 < a-r) → 1.8 ≤ q
  q76 : (15 < a ∨ 12.5 < a ∧ 2.7 < a-r ∨ 10.75 < a ∧ 3.65 < a-r) → 1.9 ≤ q
  q82 : (15.75 < a ∨ 13.25 < a ∧ 2.7 < a-r ∨ 11.5 < a ∧ 3.65 < a-r) → 2.05 ≤ q
  q84 : (15.75 < a ∨ 13.25 < a ∧ 2.7 < a-r ∨ 11.5 < a ∧ 3.65 < a-r) → 2.1 ≤ q
  q88 : (16.75 < a ∨ 14 < a ∧ 2.7 < a-r ∨ 12.25 < a ∧ 3.65 < a-r) → 2.2 ≤ q
  q90 : (16.75 < a ∨ 14.25 < a ∧ 2.7 < a-r ∨ 12.25 < a ∧ 3.65 < a-r) → 2.25 ≤ q
  q92 : (17.25 < a ∨ 14.5 < a ∧ 2.7 < a-r ∨ 12.5 < a ∧ 3.65 < a-r) → 2.3 ≤ q
  q94 : (17.5 < a ∨ 15 < a ∧ 2.7 < a-r ∨ 12.75 < a ∧ 3.65 < a-r) → 2.35 ≤ q
  q96 : (18.5 < a ∨ 15.75 < a ∧ 2.7 < a-r ∨ 13.5 < a ∧ 3.65 < a-r) → 2.4 ≤ q
  q98 : (18.75 < a ∨ 16 < a ∧ 2.7 < a-r ∨ 13.75 < a ∧ 3.65 < a-r) → 2.45 ≤ q
  q100 : (19.75 < a ∨ 16.75 < a ∧ 2.7 < a-r ∨ 14.5 < a ∧ 3.65 < a-r) → 2.5 ≤ q
  q101 : 20 ≤ a → 2.525 ≤ q
  q102 : 20 ≤ a → 2.55 ≤ q
  q103 : 21 < a → 2.575 ≤ q
  q105 : 21.25 < a → 2.625 ≤ q
  q107 : 23.25 < a → 2.675 ≤ q
  q113 : 25 ≤ a → 2.825 ≤ q
  q114 : 28.75 < a → 2.85 ≤ q

theorem from_frontier (he : a ≤ centerHi s) (h₄ : s < 40 ↔ a < 20) (h₆ : s < 60 ↔ a < 25)
    (hb : Bands a (a-r) (centerHi s) m M β ξ c) (hf : Frontier s m j) (hq : node j ≤ q) :
    Distance r a q := by
  have base (n : ℕ) (hn : n ≤ j) : (n:ℝ)/40 ≤ q :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (by norm_num : (0:ℝ) ≤ 40)).trans hq
  have phase (n : ℕ) (ha : 10+(n:ℝ)/4 < a) : n ≤ s := by
    by_contra! ht
    have hs : (s:ℝ)+1 ≤ n := by exact_mod_cast (show s+1 ≤ n from ht)
    unfold centerHi centerLo at he
    linarith only [hs,he,ha]
  have medium (hs : s < 40) (h : 2.7 < a-r) : 2.7 ≤ m := by
    rcases hb.code with ⟨_,hM,_⟩|⟨hm,_⟩|⟨h₁,_⟩
    · linarith only [h,hM,hb.range.2]
    · exact hm.ge
    rcases h₁ with ⟨hm,_⟩|⟨_,ha⟩
    · linarith only [hm]
    exact (not_lt.mpr ha (h₄.mp hs)).elim
  have longWidth (hs : s < 40) (h : 3.65 < a-r) : 3.65 ≤ m := by
    rcases hb.code with ⟨_,hM,_⟩|⟨_,hM,_⟩|⟨h₁,_⟩
    · linarith only [h,hM,hb.range.2]
    · linarith only [h,hM,hb.range.2]
    rcases h₁ with ⟨hm,_⟩|⟨_,ha⟩
    · exact hm.ge
    exact (not_lt.mpr ha (h₄.mp hs)).elim
  have mid (hs : 40 ≤ s) : 102 ≤ j := by
    by_cases h : s < 60
    · exact hf.j102 h hs
    have := hf.j113 (by omega)
    omega
  constructor
  · intro ha
    refine le_trans (by norm_num) (base 70 ?_)
    by_cases h : s < 40
    · apply hf.j70 h
      rcases ha with hx|⟨hx,hw⟩|⟨hx,hw⟩
      · exact Or.inl (phase 17 (by norm_num;linarith only [hx]))
      · exact Or.inr (Or.inl ⟨phase 8 (by norm_num;linarith only [hx]),medium h hw⟩)
      exact Or.inr (Or.inr ⟨phase 2 (by norm_num;linarith only [hx]),longWidth h hw⟩)
    exact le_trans (by decide) (mid (by omega))
  · intro ha
    refine le_trans (by norm_num) (base 72 ?_)
    by_cases h : s < 40
    · apply hf.j72 h
      rcases ha with hx|⟨hx,hw⟩|⟨hx,hw⟩
      · exact Or.inl (phase 18 (by norm_num;linarith only [hx]))
      · exact Or.inr (Or.inl ⟨phase 9 (by norm_num;linarith only [hx]),medium h hw⟩)
      exact Or.inr (Or.inr ⟨phase 2 (by norm_num;linarith only [hx]),longWidth h hw⟩)
    exact le_trans (by decide) (mid (by omega))
  · intro ha
    refine le_trans (by norm_num) (base 76 ?_)
    by_cases h : s < 40
    · apply hf.j76 h
      rcases ha with hx|⟨hx,hw⟩|⟨hx,hw⟩
      · exact Or.inl (phase 20 (by norm_num;linarith only [hx]))
      · exact Or.inr (Or.inl ⟨phase 10 (by norm_num;linarith only [hx]),medium h hw⟩)
      exact Or.inr (Or.inr ⟨phase 3 (by norm_num;linarith only [hx]),longWidth h hw⟩)
    exact le_trans (by decide) (mid (by omega))
  · intro ha
    refine le_trans (by norm_num) (base 82 ?_)
    by_cases h : s < 40
    · apply hf.j82 h
      rcases ha with hx|⟨hx,hw⟩|⟨hx,hw⟩
      · exact Or.inl (phase 23 (by norm_num;linarith only [hx]))
      · exact Or.inr (Or.inl ⟨phase 13 (by norm_num;linarith only [hx]),medium h hw⟩)
      exact Or.inr (Or.inr ⟨phase 6 (by norm_num;linarith only [hx]),longWidth h hw⟩)
    exact le_trans (by decide) (mid (by omega))
  · intro ha
    refine le_trans (by norm_num) (base 84 ?_)
    by_cases h : s < 40
    · apply hf.j84 h
      rcases ha with hx|⟨hx,hw⟩|⟨hx,hw⟩
      · exact Or.inl (phase 23 (by norm_num;linarith only [hx]))
      · exact Or.inr (Or.inl ⟨phase 13 (by norm_num;linarith only [hx]),medium h hw⟩)
      exact Or.inr (Or.inr ⟨phase 6 (by norm_num;linarith only [hx]),longWidth h hw⟩)
    exact le_trans (by decide) (mid (by omega))
  · intro ha
    refine le_trans (by norm_num) (base 88 ?_)
    by_cases h : s < 40
    · apply hf.j88 h
      rcases ha with hx|⟨hx,hw⟩|⟨hx,hw⟩
      · exact Or.inl (phase 27 (by norm_num;linarith only [hx]))
      · exact Or.inr (Or.inl ⟨phase 16 (by norm_num;linarith only [hx]),medium h hw⟩)
      exact Or.inr (Or.inr ⟨phase 9 (by norm_num;linarith only [hx]),longWidth h hw⟩)
    exact le_trans (by decide) (mid (by omega))
  · intro ha
    refine le_trans (by norm_num) (base 90 ?_)
    by_cases h : s < 40
    · apply hf.j90 h
      rcases ha with hx|⟨hx,hw⟩|⟨hx,hw⟩
      · exact Or.inl (phase 27 (by norm_num;linarith only [hx]))
      · exact Or.inr (Or.inl ⟨phase 17 (by norm_num;linarith only [hx]),medium h hw⟩)
      exact Or.inr (Or.inr ⟨phase 9 (by norm_num;linarith only [hx]),longWidth h hw⟩)
    exact le_trans (by decide) (mid (by omega))
  · intro ha
    refine le_trans (by norm_num) (base 92 ?_)
    by_cases h : s < 40
    · apply hf.j92 h
      rcases ha with hx|⟨hx,hw⟩|⟨hx,hw⟩
      · exact Or.inl (phase 29 (by norm_num;linarith only [hx]))
      · exact Or.inr (Or.inl ⟨phase 18 (by norm_num;linarith only [hx]),medium h hw⟩)
      exact Or.inr (Or.inr ⟨phase 10 (by norm_num;linarith only [hx]),longWidth h hw⟩)
    exact le_trans (by decide) (mid (by omega))
  · intro ha
    refine le_trans (by norm_num) (base 94 ?_)
    by_cases h : s < 40
    · apply hf.j94 h
      rcases ha with hx|⟨hx,hw⟩|⟨hx,hw⟩
      · exact Or.inl (phase 30 (by norm_num;linarith only [hx]))
      · exact Or.inr (Or.inl ⟨phase 20 (by norm_num;linarith only [hx]),medium h hw⟩)
      exact Or.inr (Or.inr ⟨phase 11 (by norm_num;linarith only [hx]),longWidth h hw⟩)
    exact le_trans (by decide) (mid (by omega))
  · intro ha
    refine le_trans (by norm_num) (base 96 ?_)
    by_cases h : s < 40
    · apply hf.j96 h
      rcases ha with hx|⟨hx,hw⟩|⟨hx,hw⟩
      · exact Or.inl (phase 34 (by norm_num;linarith only [hx]))
      · exact Or.inr (Or.inl ⟨phase 23 (by norm_num;linarith only [hx]),medium h hw⟩)
      exact Or.inr (Or.inr ⟨phase 14 (by norm_num;linarith only [hx]),longWidth h hw⟩)
    exact le_trans (by decide) (mid (by omega))
  · intro ha
    refine le_trans (by norm_num) (base 98 ?_)
    by_cases h : s < 40
    · apply hf.j98 h
      rcases ha with hx|⟨hx,hw⟩|⟨hx,hw⟩
      · exact Or.inl (phase 35 (by norm_num;linarith only [hx]))
      · exact Or.inr (Or.inl ⟨phase 24 (by norm_num;linarith only [hx]),medium h hw⟩)
      exact Or.inr (Or.inr ⟨phase 15 (by norm_num;linarith only [hx]),longWidth h hw⟩)
    exact le_trans (by decide) (mid (by omega))
  · intro ha
    refine le_trans (by norm_num) (base 100 ?_)
    by_cases h : s < 40
    · apply hf.j100 h
      rcases ha with hx|⟨hx,hw⟩|⟨hx,hw⟩
      · exact Or.inl (phase 39 (by norm_num;linarith only [hx]))
      · exact Or.inr (Or.inl ⟨phase 27 (by norm_num;linarith only [hx]),medium h hw⟩)
      exact Or.inr (Or.inr ⟨phase 18 (by norm_num;linarith only [hx]),longWidth h hw⟩)
    exact le_trans (by decide) (mid (by omega))
  · intro ha
    refine le_trans (by norm_num) (base 101 ?_)
    by_cases h : s < 60
    · exact hf.j101 h (le_of_not_gt fun h => not_lt.mpr ha (h₄.mp h))
    exact le_trans (by decide) (hf.j113 (by omega))
  · intro ha
    refine le_trans (by norm_num) (base 102 ?_)
    by_cases h : s < 60
    · exact hf.j102 h (le_of_not_gt fun h => not_lt.mpr ha (h₄.mp h))
    exact le_trans (by decide) (hf.j113 (by omega))
  · intro ha
    refine le_trans (by norm_num) (base 103 ?_)
    by_cases h : s < 60
    · exact hf.j103 h (phase 44 (by norm_num;linarith only [ha]))
    exact le_trans (by decide) (hf.j113 (by omega))
  · intro ha
    refine le_trans (by norm_num) (base 105 ?_)
    by_cases h : s < 60
    · exact hf.j105 h (phase 45 (by norm_num;linarith only [ha]))
    exact le_trans (by decide) (hf.j113 (by omega))
  · intro ha
    refine le_trans (by norm_num) (base 107 ?_)
    by_cases h : s < 60
    · exact hf.j107 h (phase 53 (by norm_num;linarith only [ha]))
    exact le_trans (by decide) (hf.j113 (by omega))
  · intro ha
    refine le_trans (by norm_num) (base 113 ?_)
    exact hf.j113 (le_of_not_gt fun h => not_lt.mpr ha (h₆.mp h))
  · intro ha
    refine le_trans (by norm_num) (base 114 ?_)
    exact hf.j114 (phase 75 (by norm_num;linarith only [ha]))

theorem candidate (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    Distance r a q := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [hi.first] : 10 ≤ a) ha
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have row := row_code hb h₄ h₆
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hu hc hh (next:=false) (by simp)
  have hj := first_possible (active_cell ht hi.risk hq hc hh hn)
  have hj' : 66 ≤ j := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans hj
  exact from_frontier he.2 h₄ h₆ hb (frontier hp row hj' hn) hh.qCell.1

theorem marked_departure (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (hm : Marked.ThreeBounds (R (p.fit T)) a) :
    let f := R (p.fit T)
    ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧ NearConclusion f a L ∧
      FirstDeparture f a L q ∧ Reach T f a q ∧ GeneralJumpBounds r a q ∧ Distance r a q ∧
      (Zone r a → ∀ u, Candidate T f a q u → JumpOrRisk T f a q u) := by
  obtain ⟨L,q,hq,hq',hu,hr,hd⟩ := Calc.exit_verified ht hk hp hi ha
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have ho := candidate_reach ht hk' hi hu hr hd
  have hc := actual_candidate ht hk' hi hr hd
  exact ⟨L,q,hq,hq',hu,hr,hd,ho,
    general_candidate ht hp hk hi ha hm ho hq (hq'.trans_le hu) hc,
    candidate ht hp hk hi ha hm ho hq (hq'.trans_le hu) hc,
    fun hz _ => jump_or_risk ht hp hk hi ha hz ho hq (hq'.trans_le hu)⟩

theorem departure (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41) (hl : 11.80 < a) :
    let f := R (p.fit T)
    ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧ NearConclusion f a L ∧
      FirstDeparture f a L q ∧ Reach T f a q ∧ GeneralJumpBounds r a q ∧ Distance r a q ∧
      (Zone r a → ∀ u, Candidate T f a q u → JumpOrRisk T f a q u) :=
  marked_departure ht hp hk hi ha (automatic_marks hi hl)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Aligned

open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidTight -/
section

/-! Appendix E.10, the second-pass short displacement test (4518).
Only the case in which the risk index is below 22 needs a separate
calculation here. The short displacement and price inequalities cap j.
Each remaining strip uses a lower comparison for the pressure, keeping
the exact mass parameter on the last three strips of the middle row. -/
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight
open GateCount
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 400000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h b K : ℕ} {m L β ξ c y v : ℝ} {next : Bool}

theorem short_cap (hg : priceGate i j k) (hl : j+76 ≤ i)
    (hd : i < j+100) (hk : k < K) (he : 2000*K+50000 ≤ 4*(h+1)^2) :
    j ≤ h := by
  by_contra! hj
  have hh : 4*(j:ℤ)^2 < 2000*((k:ℤ)+1)+
      5*(if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j+1)^2 else ((i:ℤ)-j)^2) := hg.2.2
  rw [if_pos (by omega : 0 ≤ (i:ℤ)-j)] at hh
  have hb := pow_le_pow_left₀ (by omega : 0 ≤ (i:ℤ)-j+1)
    (by omega : (i:ℤ)-j+1 ≤ 100) 2
  have ht := pow_le_pow_left₀ (by omega : 0 ≤ (h:ℤ)+1)
    (by omega : (h:ℤ)+1 ≤ j) 2
  have he' : 2000*(K:ℤ)+50000 ≤ 4*((h:ℤ)+1)^2 := by exact_mod_cast he
  have hk' : (k:ℤ)+1 ≤ K := by omega
  linarith only [hh,hb,ht,he',hk']

structure Pressure (p : Parameters) (s i j k : ℕ) (m β : ℝ) : Prop where
  gate : priceGate i j k
  start : 101 ≤ i
  stop : j ≤ 229
  bound : ∀ M : ℝ, ∀ n : ℕ, M ≤ floorProb p s j m → 0 < M →
    1.275-baseP i β ≤ edge (80+n) →
    gapFloor i j^2*debitRows M β i n < floorV k+0.01

theorem fromCell (hn : Necessary p next s i j k m L β ξ c y v) :
    Pressure p s i j k m β :=
  ⟨hn.gate,hn.indices.2.1,hn.indices.2.2.2.2.1,
   fun M n he hm hz => (hn.pressure M 1 n he hm hz (by norm_num)).1⟩

theorem coarse (hc : RowCode s m L β ξ c)
    (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hf : β ≤ 0.20 ∨ i+2 ≤ u) (hr : K ≤ lowerRisk z l u h)
    (hk : k < K) (hn : Pressure p s i j k m β) : False := by
  obtain ⟨_,hb,ha⟩ := row_bounds hc
  have he : val (earnings z l u) ≤ debitRows (Sharp.trialM z) β i (5*blocks l) := by
    rcases hf with h|h
    · exact earnings_le hl hi hu hb h hz
    exact whole_earnings hl hi h hb ha hz
  have hg := (lowerRisk_le (z:=z) (u:=u) hi hj hl hn.stop).trans
    (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  have hw := hn.bound _ _ hm (Sharp.trialM_pos hz)
    (admissible (by omega : 100 ≤ l) hi hb)
  have hs : (k:ℝ)+1 ≤ lowerRisk z l u h := by exact_mod_cast (show k+1 ≤ lowerRisk z l u h by omega)
  unfold floorV at hg hw
  linarith only [hg,hw,hs]

def precise (z i b h : ℕ) := (spanGap i h)^2 * Aligned.score z (i+b) / (400*unit)

theorem precise_le (hj : j ≤ h) (hi : 101 ≤ i) (hr : j ≤ 229) :
    floorV (precise z i b h) ≤ (gapFloor i j)^2 * val (Aligned.score z (i+b)) := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr
    (Nat.div_mul_le_self ((spanGap i h)^2 * Aligned.score z (i+b)) (400*unit))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] at hh
  have h₀ : (spanGap i h:ℝ)/200 ≤ (spanGap i j:ℝ)/200 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by unfold spanGap;omega)) (by norm_num)
  have hn := pow_le_pow_left₀ (by positivity) (h₀.trans (span_lower hi hr)) 2
  unfold floorV precise val
  rw [←mul_div_assoc,le_div_iff₀ unit_pos]
  linarith only [hh,mul_le_mul_of_nonneg_right hn
    (Nat.cast_nonneg (α:=ℝ) (Aligned.score z (i+b)))]

theorem fine (hw : β=(b:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hj : j ≤ h) (he : K ≤ precise z i b h) (hk : k < K)
    (hn : Pressure p s i j k m β) : False := by
  have hi := hn.start
  have hg := (precise_le (z:=z) (b:=b) hj hi hn.stop).trans
    (mul_le_mul_of_nonneg_left (Aligned.price hi hw hz) (sq_nonneg _))
  have hx := hn.bound _ _ hm (Sharp.trialM_pos hz) (Aligned.usable hi hw)
  have hs : (k:ℝ)+1 ≤ precise z i b h := by exact_mod_cast (show k+1 ≤ precise z i b h by omega)
  unfold floorV at hg hx
  linarith only [hg,hx,hs]

private theorem p94_24_strip35_22_93 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 35 ≤ s) (hj : 93 ≤ j) (hh : j ≤ 109) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 33 ≤ floorProb p s j m :=
    (Lift.mass (s:=35) (j:=93) (w:=76) (q:=32) (n:=1) hp (by decide)
      (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h193 : i ≤ 193
  · exact coarse (l:=169) (u:=195) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)
  by_cases h203 : i ≤ 203
  · exact coarse (l:=194) (u:=205) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)
  by_cases h206 : i ≤ 206
  · exact coarse (l:=204) (u:=208) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)
  by_cases h207 : i ≤ 207
  · exact coarse (l:=207) (u:=209) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=208) (u:=210) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)

private theorem p94_24_strip35_22_110 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 35 ≤ s) (hj : 110 ≤ j) (hh : j ≤ 115) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 37 ≤ floorProb p s j m :=
    (Lift.mass (s:=35) (j:=110) (w:=76) (q:=35) (n:=2) hp (by decide)
      (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h205 : i ≤ 205
  · exact coarse (l:=186) (u:=207) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)
  by_cases h212 : i ≤ 212
  · exact coarse (l:=206) (u:=214) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=213) (u:=216) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)

private theorem p94_24_strip35_22_116 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 35 ≤ s) (hj : 116 ≤ j) (hh : j ≤ 117) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 38 ≤ floorProb p s j m :=
    (Lift.mass (s:=35) (j:=116) (w:=76) (q:=36) (n:=2) hp (by decide)
      (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h209 : i ≤ 209
  · exact coarse (l:=192) (u:=211) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)
  by_cases h214 : i ≤ 214
  · exact coarse (l:=210) (u:=216) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)
  by_cases h215 : i ≤ 215
  · exact coarse (l:=215) (u:=217) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=216) (u:=218) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)

private theorem p94_24_strip35_22_118 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 35 ≤ s) (hj : 118 ≤ j) (hh : j ≤ 118) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 39 ≤ floorProb p s j m :=
    (Lift.mass (s:=35) (j:=118) (w:=76) (q:=37) (n:=2) hp (by decide)
      (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h210 : i ≤ 210
  · exact coarse (l:=194) (u:=212) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)
  by_cases h215 : i ≤ 215
  · exact coarse (l:=211) (u:=217) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=216) (u:=219) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)

theorem cover35_22_93 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 35 ≤ s) (hj : 93 ≤ j) (hh : j ≤ 118) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  by_cases h109 : j ≤ 109
  · exact p94_24_strip35_22_93 hp hc hs (by omega) h109 hk hl hd hn
  by_cases h115 : j ≤ 115
  · exact p94_24_strip35_22_110 hp hc hs (by omega) h115 hk hl hd hn
  by_cases h117 : j ≤ 117
  · exact p94_24_strip35_22_116 hp hc hs (by omega) h117 hk hl hd hn
  exact p94_24_strip35_22_118 hp hc hs (by omega) hh hk hl hd hn

private theorem p94_24_strip40_22_119 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 119 ≤ j) (hh : j ≤ 122) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=40) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h215 : i ≤ 215
  · exact coarse (l:=195) (u:=215) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=216) (u:=221) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)

private theorem p94_24_strip40_22_123 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 123 ≤ j) (hh : j ≤ 123) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=40) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h217 : i ≤ 217
  · exact coarse (l:=199) (u:=217) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=218) (u:=222) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)

theorem cover40_22_119 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 119 ≤ j) (hh : j ≤ 123) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  by_cases h122 : j ≤ 122
  · exact p94_24_strip40_22_119 hp hc hs (by omega) h122 hk hl hd hn
  exact p94_24_strip40_22_123 hp hc hs (by omega) hh hk hl hd hn

private theorem p94_24_strip45_22_124 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 45 ≤ s) (hj : 124 ≤ j) (hh : j ≤ 128) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=43) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h221 : i ≤ 221
  · exact coarse (l:=200) (u:=221) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=222) (u:=227) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)

private theorem p94_24_strip45_22_129 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 45 ≤ s) (hj : 129 ≤ j) (hh : j ≤ 129) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=44) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h223 : i ≤ 223
  · exact coarse (l:=205) (u:=223) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=224) (u:=228) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)

theorem cover45_22_124 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 45 ≤ s) (hj : 124 ≤ j) (hh : j ≤ 129) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  by_cases h128 : j ≤ 128
  · exact p94_24_strip45_22_124 hp hc hs (by omega) h128 hk hl hd hn
  exact p94_24_strip45_22_129 hp hc hs (by omega) hh hk hl hd hn

private theorem p94_24_strip50_22_130 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 50 ≤ s) (hj : 130 ≤ j) (hh : j ≤ 133) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=47) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h226 : i ≤ 226
  · exact coarse (l:=206) (u:=226) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=227) (u:=232) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)

private theorem p94_24_strip50_22_134 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 50 ≤ s) (hj : 134 ≤ j) (hh : j ≤ 135) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=48) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h229 : i ≤ 229
  · exact coarse (l:=210) (u:=229) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=230) (u:=234) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)

private theorem p94_24_strip50_22_136 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 50 ≤ s) (hj : 136 ≤ j) (hh : j ≤ 136) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=49) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h230 : i ≤ 230
  · exact coarse (l:=212) (u:=230) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=231) (u:=235) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)

theorem cover50_22_130 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 50 ≤ s) (hj : 130 ≤ j) (hh : j ≤ 136) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  by_cases h133 : j ≤ 133
  · exact p94_24_strip50_22_130 hp hc hs (by omega) h133 hk hl hd hn
  by_cases h135 : j ≤ 135
  · exact p94_24_strip50_22_134 hp hc hs (by omega) h135 hk hl hd hn
  exact p94_24_strip50_22_136 hp hc hs (by omega) hh hk hl hd hn

private theorem p94_24_strip55_22_137 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 55 ≤ s) (hj : 137 ≤ j) (hh : j ≤ 138) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=52) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h232 : i ≤ 232
  · exact coarse (l:=213) (u:=232) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=233) (u:=237) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)

private theorem p94_24_strip55_22_139 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 55 ≤ s) (hj : 139 ≤ j) (hh : j ≤ 140) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=52) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h234 : i ≤ 234
  · exact coarse (l:=215) (u:=234) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=235) (u:=239) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)

private theorem p94_24_strip55_22_141 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 55 ≤ s) (hj : 141 ≤ j) (hh : j ≤ 141) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=53) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h235 : i ≤ 235
  · exact coarse (l:=217) (u:=235) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=236) (u:=240) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)

theorem cover55_22_137 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 55 ≤ s) (hj : 137 ≤ j) (hh : j ≤ 141) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  by_cases h138 : j ≤ 138
  · exact p94_24_strip55_22_137 hp hc hs (by omega) h138 hk hl hd hn
  by_cases h140 : j ≤ 140
  · exact p94_24_strip55_22_139 hp hc hs (by omega) h140 hk hl hd hn
  exact p94_24_strip55_22_141 hp hc hs (by omega) hh hk hl hd hn

private theorem p94_24_strip58_22_142 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 58 ≤ s) (hj : 142 ≤ j) (hh : j ≤ 142) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=55) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h236 : i ≤ 236
  · exact coarse (l:=218) (u:=236) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=237) (u:=241) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)

private theorem p94_24_strip58_22_143 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 58 ≤ s) (hj : 143 ≤ j) (hh : j ≤ 143) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=55) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h238 : i ≤ 238
  · exact coarse (l:=219) (u:=238) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=239) (u:=242) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)

theorem cover58_22_142 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 58 ≤ s) (hj : 142 ≤ j) (hh : j ≤ 143) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  by_cases h142 : j ≤ 142
  · exact p94_24_strip58_22_142 hp hc hs (by omega) h142 hk hl hd hn
  exact p94_24_strip58_22_143 hp hc hs (by omega) hh hk hl hd hn

private theorem p94_24_strip58_22_144 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 58 ≤ s) (ha : s < 60) (hj : 144 ≤ j) (hh : j ≤ 150) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=55) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(6:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h238 : i ≤ 238
  · exact coarse (l:=220) (u:=238) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  by_cases h242 : i ≤ 242
  · exact coarse (l:=239) (u:=242) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  by_cases h243 : i ≤ 243
  · have hi : i = 243 := by omega
    subst i
    exact fine (b:=6) hw hM (by decide) hh (by decide +kernel) hk (fromCell hn)
  by_cases h244 : i ≤ 244
  · have hi : i = 244 := by omega
    subst i
    exact fine (b:=6) hw hM (by decide) hh (by decide +kernel) hk (fromCell hn)
  by_cases h245 : i ≤ 245
  · have hi : i = 245 := by omega
    subst i
    exact fine (b:=6) hw hM (by decide) hh (by decide +kernel) hk (fromCell hn)
  by_cases h246 : i ≤ 246
  · have hi : i = 246 := by omega
    subst i
    exact fine (b:=6) hw hM (by decide) hh (by decide +kernel) hk (fromCell hn)
  by_cases h247 : i ≤ 247
  · have hi : i = 247 := by omega
    subst i
    exact fine (b:=6) hw hM (by decide) hh (by decide +kernel) hk (fromCell hn)
  by_cases h248 : i ≤ 248
  · have hi : i = 248 := by omega
    subst i
    exact fine (b:=6) hw hM (by decide) hh (by decide +kernel) hk (fromCell hn)
  have hi : i = 249 := by omega
  subst i
  exact fine (b:=6) hw hM (by decide) hh (by decide +kernel) hk (fromCell hn)

private theorem p94_24_strip58_22_151 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 58 ≤ s) (ha : s < 60) (hj : 151 ≤ j) (hh : j ≤ 152) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=57) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(6:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h241 : i ≤ 241
  · exact coarse (l:=227) (u:=241) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  by_cases h245 : i ≤ 245
  · exact coarse (l:=242) (u:=245) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  by_cases h246 : i ≤ 246
  · have hi : i = 246 := by omega
    subst i
    exact fine (b:=6) hw hM (by decide) hh (by decide +kernel) hk (fromCell hn)
  by_cases h247 : i ≤ 247
  · have hi : i = 247 := by omega
    subst i
    exact fine (b:=6) hw hM (by decide) hh (by decide +kernel) hk (fromCell hn)
  by_cases h248 : i ≤ 248
  · have hi : i = 248 := by omega
    subst i
    exact fine (b:=6) hw hM (by decide) hh (by decide +kernel) hk (fromCell hn)
  by_cases h249 : i ≤ 249
  · have hi : i = 249 := by omega
    subst i
    exact fine (b:=6) hw hM (by decide) hh (by decide +kernel) hk (fromCell hn)
  by_cases h250 : i ≤ 250
  · have hi : i = 250 := by omega
    subst i
    exact fine (b:=6) hw hM (by decide) hh (by decide +kernel) hk (fromCell hn)
  have hi : i = 251 := by omega
  subst i
  exact fine (b:=6) hw hM (by decide) hh (by decide +kernel) hk (fromCell hn)

private theorem p94_24_strip58_22_153 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 58 ≤ s) (ha : s < 60) (hj : 153 ≤ j) (hh : j ≤ 153) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(6:ℝ)/40 := by cases hc <;> first | omega | norm_num
  by_cases h243 : i ≤ 243
  · exact coarse (l:=229) (u:=243) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  by_cases h246 : i ≤ 246
  · exact coarse (l:=244) (u:=246) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  by_cases h247 : i ≤ 247
  · have hi : i = 247 := by omega
    subst i
    exact fine (b:=6) hw hM (by decide) hh (by decide +kernel) hk (fromCell hn)
  by_cases h248 : i ≤ 248
  · have hi : i = 248 := by omega
    subst i
    exact fine (b:=6) hw hM (by decide) hh (by decide +kernel) hk (fromCell hn)
  by_cases h249 : i ≤ 249
  · have hi : i = 249 := by omega
    subst i
    exact fine (b:=6) hw hM (by decide) hh (by decide +kernel) hk (fromCell hn)
  by_cases h250 : i ≤ 250
  · have hi : i = 250 := by omega
    subst i
    exact fine (b:=6) hw hM (by decide) hh (by decide +kernel) hk (fromCell hn)
  by_cases h251 : i ≤ 251
  · have hi : i = 251 := by omega
    subst i
    exact fine (b:=6) hw hM (by decide) hh (by decide +kernel) hk (fromCell hn)
  have hi : i = 252 := by omega
  subst i
  exact fine (b:=6) hw hM (by decide) hh (by decide +kernel) hk (fromCell hn)

theorem cover58_22_144 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 58 ≤ s) (ha : s < 60) (hj : 144 ≤ j) (hh : j ≤ 153) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  by_cases h150 : j ≤ 150
  · exact p94_24_strip58_22_144 hp hc hs ha (by omega) h150 hk hl hd hn
  by_cases h152 : j ≤ 152
  · exact p94_24_strip58_22_151 hp hc hs ha (by omega) h152 hk hl hd hn
  exact p94_24_strip58_22_153 hp hc hs ha (by omega) hh hk hl hd hn

private theorem p94_24_strip60_22_93 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hj : 93 ≤ j) (hh : j ≤ 134) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=100) (q:=48) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h213 : i ≤ 213
  · exact coarse (l:=169) (u:=213) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  by_cases h229 : i ≤ 229
  · exact coarse (l:=214) (u:=229) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=230) (u:=233) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)

private theorem p94_24_strip60_22_135 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hj : 135 ≤ j) (hh : j ≤ 147) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=100) (q:=59) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h239 : i ≤ 239
  · exact coarse (l:=211) (u:=239) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=240) (u:=246) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)

private theorem p94_24_strip60_22_148 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hj : 148 ≤ j) (hh : j ≤ 153) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=100) (q:=63) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h246 : i ≤ 246
  · exact coarse (l:=224) (u:=246) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=247) (u:=252) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)

theorem cover60_22_93 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hj : 93 ≤ j) (hh : j ≤ 153) (hk : k < 22)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  by_cases h134 : j ≤ 134
  · exact p94_24_strip60_22_93 hp hc hs (by omega) h134 hk hl hd hn
  by_cases h147 : j ≤ 147
  · exact p94_24_strip60_22_135 hp hc hs (by omega) h147 hk hl hd hn
  exact p94_24_strip60_22_148 hp hc hs (by omega) hh hk hl hd hn

private theorem p94_24_strip32_13_119 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 32 ≤ s) (hj : 119 ≤ j) (hh : j ≤ 131) (hk : k < 13)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 37 ≤ floorProb p s j m :=
    (Lift.mass (s:=32) (j:=119) (w:=76) (q:=36) (n:=1) hp (by decide)
      (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h221 : i ≤ 221
  · exact coarse (l:=195) (u:=223) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)
  by_cases h228 : i ≤ 228
  · exact coarse (l:=222) (u:=230) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=229) (u:=232) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)

private theorem p94_24_strip32_13_132 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 32 ≤ s) (hj : 132 ≤ j) (hh : j ≤ 135) (hk : k < 13)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 40 ≤ floorProb p s j m :=
    (Lift.mass (s:=32) (j:=132) (w:=76) (q:=38) (n:=2) hp (by decide)
      (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h228 : i ≤ 228
  · exact coarse (l:=208) (u:=230) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)
  by_cases h233 : i ≤ 233
  · exact coarse (l:=229) (u:=235) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=234) (u:=236) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)

private theorem p94_24_strip32_13_136 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 32 ≤ s) (hj : 136 ≤ j) (hh : j ≤ 137) (hk : k < 13)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 41 ≤ floorProb p s j m :=
    (Lift.mass (s:=32) (j:=136) (w:=76) (q:=39) (n:=2) hp (by decide)
      (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h230 : i ≤ 230
  · exact coarse (l:=212) (u:=232) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)
  by_cases h235 : i ≤ 235
  · exact coarse (l:=231) (u:=237) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=236) (u:=238) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)

theorem cover32_13_119 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 32 ≤ s) (hj : 119 ≤ j) (hh : j ≤ 137) (hk : k < 13)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  by_cases h131 : j ≤ 131
  · exact p94_24_strip32_13_119 hp hc hs (by omega) h131 hk hl hd hn
  by_cases h135 : j ≤ 135
  · exact p94_24_strip32_13_132 hp hc hs (by omega) h135 hk hl hd hn
  exact p94_24_strip32_13_136 hp hc hs (by omega) hh hk hl hd hn

private theorem p94_24_strip40_15_124 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 124 ≤ j) (hh : j ≤ 134) (hk : k < 15)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=41) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h226 : i ≤ 226
  · exact coarse (l:=200) (u:=226) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=227) (u:=233) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)

private theorem p94_24_strip40_15_135 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 135 ≤ j) (hh : j ≤ 139) (hk : k < 15)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=43) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h232 : i ≤ 232
  · exact coarse (l:=211) (u:=232) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=233) (u:=238) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)

private theorem p94_24_strip40_15_140 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 140 ≤ j) (hh : j ≤ 141) (hk : k < 15)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=44) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h235 : i ≤ 235
  · exact coarse (l:=216) (u:=235) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=236) (u:=240) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)

theorem cover40_15_124 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 124 ≤ j) (hh : j ≤ 141) (hk : k < 15)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  by_cases h134 : j ≤ 134
  · exact p94_24_strip40_15_124 hp hc hs (by omega) h134 hk hl hd hn
  by_cases h139 : j ≤ 139
  · exact p94_24_strip40_15_135 hp hc hs (by omega) h139 hk hl hd hn
  exact p94_24_strip40_15_140 hp hc hs (by omega) hh hk hl hd hn

private theorem p94_24_strip50_17_137 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 50 ≤ s) (hj : 137 ≤ j) (hh : j ≤ 143) (hk : k < 17)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=49) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h236 : i ≤ 236
  · exact coarse (l:=213) (u:=236) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=237) (u:=242) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)

private theorem p94_24_strip50_17_144 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 50 ≤ s) (hj : 144 ≤ j) (hh : j ≤ 144) (hk : k < 17)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨he,hM⟩ := row_credit (w:=76) (q:=51) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h240 : i ≤ 240
  · exact coarse (l:=220) (u:=240) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=241) (u:=243) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inl he) (by decide +kernel) hk (fromCell hn)

theorem cover50_17_137 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 50 ≤ s) (hj : 137 ≤ j) (hh : j ≤ 144) (hk : k < 17)
    (hl : j+76 ≤ i) (hd : i < j+100)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  by_cases h143 : j ≤ 143
  · exact p94_24_strip50_17_137 hp hc hs (by omega) h143 hk hl hd hn
  exact p94_24_strip50_17_144 hp hc hs (by omega) hh hk hl hd hn

structure Window (s i j k : ℕ) : Prop where
  low : 32 ≤ s
  high : s < 58
  start : 119 ≤ j
  stop : j ≤ 153
  risk : 13 ≤ k
  risk' : k < 22
  short : i < j+100
  guard : 2838 ≤ 50*s+5*i
  band40 : 40 ≤ s → 124 ≤ j ∧ 15 ≤ k
  band45 : 45 ≤ s → 130 ≤ j
  band50 : 50 ≤ s → 137 ≤ j ∧ 17 ≤ k
  band55 : 55 ≤ s → 142 ≤ j

theorem narrow (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hj : 93 ≤ j)
    (hl : j+76 ≤ i) (hd : i < j+100) (hg : 2838 ≤ 50*s+5*i) (hk : k < 22)
    (hn : Necessary p next s i j k m L β ξ c y v) : Window s i j k := by
  have hu : j ≤ 153 := short_cap hn.gate hl hd hk (by decide)
  have hs : 32 ≤ s := by omega
  have hs' : s < 60 := lt_of_not_ge fun h => cover60_22_93 hp hc h hj hu hk hl hd hn
  have h₁ : 119 ≤ j := by
    by_contra! h
    exact cover35_22_93 hp hc (by omega) hj (by omega) hk hl hd hn
  have h₂ (he : 40 ≤ s) : 124 ≤ j := by
    by_contra! h
    exact cover40_22_119 hp hc he h₁ (by omega) hk hl hd hn
  have h₃ (he : 45 ≤ s) : 130 ≤ j := by
    by_contra! h
    exact cover45_22_124 hp hc he (h₂ (by omega)) (by omega) hk hl hd hn
  have h₄ (he : 50 ≤ s) : 137 ≤ j := by
    by_contra! h
    exact cover50_22_130 hp hc he (h₃ (by omega)) (by omega) hk hl hd hn
  have h₅ (he : 55 ≤ s) : 142 ≤ j := by
    by_contra! h
    exact cover55_22_137 hp hc he (h₄ (by omega)) (by omega) hk hl hd hn
  refine ⟨hs,?_,h₁,hu,?_,hk,hd,hg,fun h => ⟨h₂ h,?_⟩,h₃,fun h => ⟨h₄ h,?_⟩,h₅⟩
  · by_contra! h
    by_cases he : j ≤ 143
    · exact cover58_22_142 hp hc h (h₅ (by omega)) he hk hl hd hn
    exact cover58_22_144 hp hc h hs' (by omega) hu hk hl hd hn
  · by_contra! h
    exact cover32_13_119 hp hc hs h₁ (short_cap hn.gate hl hd h (by decide)) h hl hd hn
  · by_contra! he
    exact cover40_15_124 hp hc h (h₂ h) (short_cap hn.gate hl hd he (by decide)) he hl hd hn
  · by_contra! he
    exact cover50_17_137 hp hc h (h₄ h) (short_cap hn.gate hl hd he (by decide)) he hl hd hn

theorem small_limit (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hf : firstOK i j k)
    (hk : k < 22) (hw : s < 32 ∨ 58 ≤ s ∨ j < 119 ∨ 153 < j ∨ k < 13)
    (hn : Necessary p next s i j k m L β ξ c y v) :
    i < j+100 → 50*s+5*i < 2838 := by
  intro hd
  by_contra! hg
  obtain ⟨hs,hs',hj,hu,hk',_⟩ := narrow hp hc hf.2.1 hf.2.2.1 hd hg hk hn
  omega

theorem late_limit (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hf : firstOK i j k)
    (hk : k < 22) (hs : 58 ≤ s)
    (hn : Necessary p next s i j k m L β ξ c y v) : j+100 ≤ i := by
  have := small_limit hp hc hf hk (Or.inr (Or.inl hs)) hn
  omega

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight

open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidCross -/
section

/-! The low-risk short displacement test can be localized without
assuming success of the first pass or any of the cone rejections. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near PacketEstimate
set_option maxHeartbeats 24000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m M β ξ c y v : ℝ} {next : Bool}

theorem crossing (hp : p.σ=5) (hc : RowCode s m M β ξ c)
    (hj : 66 ≤ j) (hd : i < j+100) (hg : 2838 ≤ 50*s+5*i) (hk : k < 22)
    (hn : Necessary p next s i j k m M β ξ c y v) : Window s i j k := by
  by_cases hs : 37 ≤ s
  · have h₉ := wide_over_230 hp hc (broad_wide (Or.inl hs)) hj hn
    have hi := (move37 hp hc (Or.inl hs) h₉ (by omega) hn).1
    exact narrow hp hc h₉ hi hd hg hk hn
  have hi : 208 ≤ i := by omega
  refine narrow hp hc (by omega) ?_ hd hg hk hn
  by_contra! hu
  have hh : j ≤ 143 := signed_gate (d:=76) (g:=0) hn.gate hn.indices.2.1
    hn.indices.2.2.2.2.1 (by omega) (by decide) (by decide) (by decide)
    (fun hx => not_le.mpr hu hx.1)
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 42 ≤ floorProb p s j m :=
    (Lift.mass (s:=35) (j:=133) (w:=76) (q:=40) (n:=2) hp (by decide)
      (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp (by omega) (by omega) hm)
  by_cases h : i ≤ 214
  · exact coarse (l:=208) (u:=216) hc hM (by decide) (by decide) hi
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)
  exact coarse (l:=215) (u:=220) hc hM (by decide) (by decide) (by omega)
    (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk (fromCell hn)

variable {T : ℝ → ℝ} {r a u q V : ℝ}

structure ShortRange (a q V : ℝ) : Prop where
  center : a ∈ Icc (18:ℝ) 24.5
  departure : q ∈ Ico (2.975:ℝ) 3.85
  risk : V ∈ Ico (0.13:ℝ) 0.22
  over20 : 20 ≤ a → 3.1 ≤ q ∧ 0.15 ≤ V
  over21 : 21.25 < a → 3.25 ≤ q
  over22 : 22.5 < a → 3.425 ≤ q ∧ 0.17 ≤ V
  over23 : 23.75 < a → 3.55 ≤ q

theorem real_window (hh : TieBox i j k q (u-(a+q)) V)
    (he : a ∈ Icc (centerLo s) (centerHi s)) (h₄ : s < 40 ↔ a < 20)
    (hw : Window s i j k) : ShortRange a q V := by
  have phase (n : ℕ) (hx : 10+(n:ℝ)/4 < a) : n ≤ s := by
    by_contra! ht
    have hs : (s:ℝ)+1 ≤ n := by exact_mod_cast (show s+1 ≤ n from ht)
    have ha := he.2
    unfold centerHi centerLo at ha
    linarith only [hs,ha,hx]
  have cut (n : ℕ) (h : n ≤ j) : (n:ℝ)/40 ≤ q :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num : (0:ℝ) ≤ 40)).trans hh.qCell.1
  have risk (n : ℕ) (h : n ≤ k) : (n:ℝ)/100 ≤ V :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num : (0:ℝ) ≤ 100)).trans hh.vCell.1
  refine ⟨?_,⟨le_trans (by norm_num) (cut 119 hw.start),?_⟩,
    ⟨le_trans (by norm_num) (risk 13 hw.risk),?_⟩,?_,?_,?_,?_⟩
  · have hl : (32:ℝ) ≤ s := by exact_mod_cast hw.low
    have hu : (s:ℝ) ≤ 57 := by exact_mod_cast (show s ≤ 57 from Nat.le_of_lt_succ hw.high)
    unfold centerHi centerLo at he
    constructor <;> linarith only [hl,hu,he.1,he.2]
  · have hj : (j:ℝ) ≤ 153 := by exact_mod_cast hw.stop
    have hx := hh.qCell.2
    unfold node at hx
    linarith only [hj,hx]
  · have hk : (k:ℝ) ≤ 21 := by exact_mod_cast (show k ≤ 21 from Nat.le_of_lt_succ hw.risk')
    have hx := hh.vCell.2
    unfold floorV at hx
    linarith only [hk,hx]
  · intro ha
    obtain ⟨hj,hk⟩ := hw.band40 (le_of_not_gt fun h => not_lt.mpr ha (h₄.mp h))
    exact ⟨le_trans (by norm_num) (cut 124 hj),le_trans (by norm_num) (risk 15 hk)⟩
  · intro ha
    exact le_trans (by norm_num) (cut 130 (hw.band45 (phase 45 (by norm_num;linarith only [ha]))))
  · intro ha
    obtain ⟨hj,hk⟩ := hw.band50 (phase 50 (by norm_num;linarith only [ha]))
    exact ⟨le_trans (by norm_num) (cut 137 hj),le_trans (by norm_num) (risk 17 hk)⟩
  intro ha
  exact le_trans (by norm_num) (cut 142 (hw.band55 (phase 55 (by norm_num;linarith only [ha]))))

theorem short_candidate (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u)
    (hb : 24.49 ≤ u) (hd : u-(a+q) < 2.5) (hv : R (p.fit T) u < 0.22) :
    ShortRange a q (R (p.fit T) u) := by
  have hq' := hu.trans_le (goal_bounds _ _).2
  have ha' : 11.80 < a := by linarith only [hq',hb,hd]
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [ha'] : 10 ≤ a) ha
  obtain ⟨m,M,β,ξ,c,hw⟩ := band_select hi he.2
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  have hn := necessary ht hp hk hi ho hs he hw h₆ (automatic_marks hi ha') hq hu hc hh
    (next:=false) (by simp)
  have hj := first_possible (active_cell ht hi.risk hq hc hh hn)
  have h₆₆ := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans hj
  apply real_window hh he h₄
  refine crossing hp (row_code hw h₄ h₆) h₆₆ ?_ ?_ ?_ hn
  · have hx := hh.dCell.1
    unfold floorD node at hx
    exact_mod_cast (show (i:ℝ) < (j:ℝ)+100 by linarith only [hx,hd])
  · have hx := hh.dCell.2
    have hy := hh.qCell.2
    have hz := he.2
    unfold floorD node at hx
    unfold node at hy
    unfold centerHi centerLo at hz
    exact_mod_cast (show (2838:ℝ) ≤ 50*(s:ℝ)+5*i by linarith only [hx,hy,hz,hb])
  have hx := hh.vCell.1
  unfold floorV at hx
  exact_mod_cast (show (k:ℝ) < 22 by linarith only [hx,hv])

theorem actual_crossing (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41) :
    let f := R (p.fit T)
    ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧ NearConclusion f a L ∧
      FirstDeparture f a L q ∧ Reach T f a q ∧ Candidate T f a q (T (a+q)) ∧
      (∀ u, Candidate T f a q u → 24.49 ≤ u → f u < 0.22 →
        2.5 ≤ u-(a+q) ∨ ShortRange a q (f u)) := by
  obtain ⟨L,q,hq,hq',hu,hr,hd⟩ := Calc.exit_verified ht hk hp hi ha
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have ho := candidate_reach ht hk' hi hu hr hd
  refine ⟨L,q,hq,hq',hu,hr,hd,ho,actual_candidate ht hk' hi hr hd,?_⟩
  intro u hc hb hv
  exact or_iff_not_imp_left.mpr fun h =>
    short_candidate ht hp hk hi ha ho hq (hq'.trans_le hu) hc hb (lt_of_not_ge h) hv

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight

open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewAtlasRemote -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
open Saving.Hard.Price.Acc
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option Elab.async false

def bound (j : Nat) : Prop :=
  445*215276000 + 1000*((40*j)^2 + 815^2) ≤
    445*(4000*j^2 + credit 22 j) + 1000*1630*(40*j)

instance (j : Nat) : Decidable (bound j) := by unfold bound; infer_instance

theorem group194 : ∀ t : Fin 20, bound (194+t.val) := by decide +kernel
theorem group214 : ∀ t : Fin 20, bound (214+t.val) := by decide +kernel
theorem group234 : ∀ t : Fin 20, bound (234+t.val) := by decide +kernel
theorem group254 : ∀ t : Fin 20, bound (254+t.val) := by decide +kernel
theorem group274 : ∀ t : Fin 20, bound (274+t.val) := by decide +kernel
theorem group294 : ∀ t : Fin 20, bound (294+t.val) := by decide +kernel
theorem group314 : ∀ t : Fin 20, bound (314+t.val) := by decide +kernel
theorem group334 : ∀ t : Fin 20, bound (334+t.val) := by decide +kernel
theorem group354 : ∀ t : Fin 20, bound (354+t.val) := by decide +kernel
theorem group374 : ∀ t : Fin 20, bound (374+t.val) := by decide +kernel
theorem group394 : ∀ t : Fin 20, bound (394+t.val) := by decide +kernel
theorem group414 : ∀ t : Fin 20, bound (414+t.val) := by decide +kernel
theorem group434 : ∀ t : Fin 20, bound (434+t.val) := by decide +kernel
theorem group454 : ∀ t : Fin 20, bound (454+t.val) := by decide +kernel
theorem group474 : ∀ t : Fin 20, bound (474+t.val) := by decide +kernel
theorem group494 : ∀ t : Fin 20, bound (494+t.val) := by decide +kernel
theorem group514 : ∀ t : Fin 20, bound (514+t.val) := by decide +kernel
theorem group534 : ∀ t : Fin 20, bound (534+t.val) := by decide +kernel
theorem group554 : ∀ t : Fin 20, bound (554+t.val) := by decide +kernel
theorem group574 : ∀ t : Fin 20, bound (574+t.val) := by decide +kernel
theorem group594 : ∀ t : Fin 20, bound (594+t.val) := by decide +kernel
theorem group614 : ∀ t : Fin 20, bound (614+t.val) := by decide +kernel
theorem group634 : ∀ t : Fin 20, bound (634+t.val) := by decide +kernel
theorem group654 : ∀ t : Fin 20, bound (654+t.val) := by decide +kernel
theorem group674 : ∀ t : Fin 20, bound (674+t.val) := by decide +kernel
theorem group694 : ∀ t : Fin 20, bound (694+t.val) := by decide +kernel
theorem group714 : ∀ t : Fin 20, bound (714+t.val) := by decide +kernel
theorem group734 : ∀ t : Fin 20, bound (734+t.val) := by decide +kernel
theorem group754 : ∀ t : Fin 20, bound (754+t.val) := by decide +kernel
theorem group774 : ∀ t : Fin 20, bound (774+t.val) := by decide +kernel
theorem group794 : ∀ t : Fin 6, bound (794+t.val) := by decide +kernel

theorem distant {j : Nat} (h : 194 ≤ j) (u : j < 800) : bound j := by
  by_cases h194 : j < 214
  · have e : bound (194+(j-194)) := group194 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 194 ≤ j by omega)] at e
  by_cases h214 : j < 234
  · have e : bound (214+(j-214)) := group214 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 214 ≤ j by omega)] at e
  by_cases h234 : j < 254
  · have e : bound (234+(j-234)) := group234 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 234 ≤ j by omega)] at e
  by_cases h254 : j < 274
  · have e : bound (254+(j-254)) := group254 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 254 ≤ j by omega)] at e
  by_cases h274 : j < 294
  · have e : bound (274+(j-274)) := group274 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 274 ≤ j by omega)] at e
  by_cases h294 : j < 314
  · have e : bound (294+(j-294)) := group294 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 294 ≤ j by omega)] at e
  by_cases h314 : j < 334
  · have e : bound (314+(j-314)) := group314 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 314 ≤ j by omega)] at e
  by_cases h334 : j < 354
  · have e : bound (334+(j-334)) := group334 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 334 ≤ j by omega)] at e
  by_cases h354 : j < 374
  · have e : bound (354+(j-354)) := group354 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 354 ≤ j by omega)] at e
  by_cases h374 : j < 394
  · have e : bound (374+(j-374)) := group374 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 374 ≤ j by omega)] at e
  by_cases h394 : j < 414
  · have e : bound (394+(j-394)) := group394 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 394 ≤ j by omega)] at e
  by_cases h414 : j < 434
  · have e : bound (414+(j-414)) := group414 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 414 ≤ j by omega)] at e
  by_cases h434 : j < 454
  · have e : bound (434+(j-434)) := group434 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 434 ≤ j by omega)] at e
  by_cases h454 : j < 474
  · have e : bound (454+(j-454)) := group454 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 454 ≤ j by omega)] at e
  by_cases h474 : j < 494
  · have e : bound (474+(j-474)) := group474 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 474 ≤ j by omega)] at e
  by_cases h494 : j < 514
  · have e : bound (494+(j-494)) := group494 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 494 ≤ j by omega)] at e
  by_cases h514 : j < 534
  · have e : bound (514+(j-514)) := group514 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 514 ≤ j by omega)] at e
  by_cases h534 : j < 554
  · have e : bound (534+(j-534)) := group534 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 534 ≤ j by omega)] at e
  by_cases h554 : j < 574
  · have e : bound (554+(j-554)) := group554 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 554 ≤ j by omega)] at e
  by_cases h574 : j < 594
  · have e : bound (574+(j-574)) := group574 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 574 ≤ j by omega)] at e
  by_cases h594 : j < 614
  · have e : bound (594+(j-594)) := group594 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 594 ≤ j by omega)] at e
  by_cases h614 : j < 634
  · have e : bound (614+(j-614)) := group614 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 614 ≤ j by omega)] at e
  by_cases h634 : j < 654
  · have e : bound (634+(j-634)) := group634 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 634 ≤ j by omega)] at e
  by_cases h654 : j < 674
  · have e : bound (654+(j-654)) := group654 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 654 ≤ j by omega)] at e
  by_cases h674 : j < 694
  · have e : bound (674+(j-674)) := group674 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 674 ≤ j by omega)] at e
  by_cases h694 : j < 714
  · have e : bound (694+(j-694)) := group694 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 694 ≤ j by omega)] at e
  by_cases h714 : j < 734
  · have e : bound (714+(j-714)) := group714 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 714 ≤ j by omega)] at e
  by_cases h734 : j < 754
  · have e : bound (734+(j-734)) := group734 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 734 ≤ j by omega)] at e
  by_cases h754 : j < 774
  · have e : bound (754+(j-754)) := group754 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 754 ≤ j by omega)] at e
  by_cases h774 : j < 794
  · have e : bound (774+(j-774)) := group774 ⟨_,by omega⟩
    rwa [Nat.add_sub_of_le (show 774 ≤ j by omega)] at e
  have e : bound (794+(j-794)) := group794 ⟨_,by omega⟩
  rwa [Nat.add_sub_of_le (show 794 ≤ j by omega)] at e

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
end

/- V14SecondPrefix -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 5800000
set_option maxRecDepth 28000
set_option Elab.async false
variable {p : Parameters} {d a x V lo hi r u v : ℝ} {m n : ℕ}

/-- In pass two the short saving chords have a direct quadratic bound. -/
def early (x : ℝ) := 0.004*rightPiece 0 x+0.00008

theorem early_nonneg (x : ℝ) : 0 ≤ early x := by
  unfold early rightPiece
  positivity

theorem first_point {z : ℝ} (hz : 0 ≤ z) (he : z ≤ x+0.05)
    (hu : u ≤ 0.04*0.087*z^2) : u ≤ early x := by
  have hs := pow_le_pow_left₀ hz
    (show z ≤ max (x-0) 0+0.05 by linarith only [he,le_max_left (x-0) 0]) 2
  unfold early rightPiece
  linarith only [hs,hu,sq_nonneg (max (x-0) 0 - 87/260)]

theorem short_chord (he : lo ≤ x) (hf : x ≤ hi) (hs : hi ≤ lo+0.05)
    (hl : lo < hi) (hz : 0 ≤ lo)
    (hu : u ≤ 0.04*0.087*lo^2) (hv : v ≤ 0.04*0.087*hi^2) :
    Saving.chord lo hi u v x ≤ early x := by
  have h₁ := first_point hz (show lo ≤ x+0.05 by linarith only [he]) hu
  have h₂ := first_point (hz.trans hl.le) (show hi ≤ x+0.05 by linarith only [he,hs]) hv
  unfold Saving.chord
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (div_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hl.le)))
    (mul_le_mul_of_nonneg_left h₂ (div_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hl.le)))) ?_
  apply le_of_eq
  have hn := (sub_pos.mpr hl).ne'
  field_simp
  ring

theorem id_int (p : Parameters) : Integrable (fun x : ℝ => x) p.source :=
  ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    p.source_moment.1).integrable (by norm_num)

theorem whole (p : Parameters) (r a d : ℝ) :
    Integrable (fun x => envelope a d (x-r)) p.source :=
  (((id_int p).sub (integrable_const r)).const_mul _).add
    ((right_integrable p r (d+a-0.05)).const_mul _)

theorem early_int (p : Parameters) (r : ℝ) :
    Integrable (fun x => early (x-r)) p.source :=
  ((right_integrable p r 0).const_mul _).add (integrable_const _)

theorem rise (n : ℕ) : Saving.knot n < Saving.knot (n+1) := by
  unfold Saving.knot;push_cast;linarith

theorem span (n : ℕ) : Saving.knot (n+1) ≤ Saving.knot n + 0.05 := by
  unfold Saving.knot;push_cast;linarith

theorem short_upper (B : ℕ → ℤ) (V : ℝ) (hn : Saving.knot n ≤ d) :
    savedCeil true V d B n ≤ 0.04*0.087*(Saving.knot n)^2 := by
  unfold savedCeil
  dsimp only
  rw [if_pos (show true = true ∧ Saving.knot n ≤ d from ⟨rfl,hn⟩)]
  exact min_le_right _ _

theorem prefix_sum (hp : p.σ=5) (B : ℕ → ℤ) (V r : ℝ) (hn : Saving.knot n ≤ d) :
    Saving.hats p r (savedCeil true V d B) n +
      (∫ x in Ioi (r+Saving.knot n), early (x-r) ∂p.source) ≤
      ∫ x in Ioi r, early (x-r) ∂p.source := by
  induction n with
  | zero => simp [Saving.hats,Saving.knot]
  | succ n ih =>
    have hl := rise n
    have hn' := hl.le.trans hn
    have hi := ih hn'
    obtain ⟨hc,he⟩ := Saving.hat_integral hp r
      (savedCeil true V d B n)
      (savedCeil true V d B (n+1)) hl.le
    have hh := early_int p r
    rw [Saving.split_tail hh (show r+Saving.knot n ≤ r+Saving.knot (n+1) by linarith only [hl])] at hi
    rw [Saving.hats,Finset.sum_range_succ,add_assoc,←he]
    refine le_trans (add_le_add le_rfl (add_le_add ?_ le_rfl)) hi
    apply setIntegral_mono_on hc.integrableOn hh.integrableOn measurableSet_Ioc
    intro x hx
    exact short_chord (by linarith only [hx.1]) (by linarith only [hx.2]) (span n) hl
      (by unfold Saving.knot;positivity) (short_upper B V hn') (short_upper B V hn)

theorem suffix (hp : p.σ=5) (ha : 0 ≤ a) (ha' : a ≤ 8)
    (hv : V+0.000001 ≤ price d a) (r : ℝ) (hm : m ≤ n) :
    Saving.hats p r (savedCeil true V d (costs V d)) n +
      (∫ x in Ioi (r+Saving.knot n), envelope a d (x-r) ∂p.source) ≤
    Saving.hats p r (savedCeil true V d (costs V d)) m +
      ∫ x in Ioi (r+Saving.knot m), envelope a d (x-r) ∂p.source := by
  induction n,hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    have hl := rise n
    obtain ⟨hc,he⟩ := Saving.hat_integral hp r
      (savedCeil true V d (costs V d) n)
      (savedCeil true V d (costs V d) (n+1)) hl.le
    have hh := whole p r a d
    rw [Saving.split_tail hh (show r+Saving.knot n ≤ r+Saving.knot (n+1) by linarith only [hl])] at ih
    rw [Saving.hats,Finset.sum_range_succ,add_assoc,←he]
    refine le_trans (add_le_add le_rfl (add_le_add ?_ le_rfl)) ih
    apply setIntegral_mono_on hc.integrableOn hh.integrableOn measurableSet_Ioc
    intro x hx
    exact point (by linarith only [hx.1]) (by linarith only [hx.2]) (span n) hl
      (knot_bound true ha ha' hv _) (knot_bound true ha ha' hv _)

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second
end
end

/- V14SecondMean -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 6900000
set_option maxRecDepth 28000
set_option Elab.async false
variable {p : Parameters} {d a x V r u v : ℝ} {m n : ℕ}

theorem early_mean (hp : p.σ=5) (r : ℝ) :
    (∫ x in Ioi r, early (x-r) ∂p.source)/tail p r =
      0.004*rightEffort p r 0+0.00008 := by
  have ht := trial_right hp r (le_refl (0:ℝ))
  rw [conditional_formula] at ht
  unfold early
  rw [integral_add ((right_integrable p r 0).const_mul _).integrableOn (integrable_const _),
    integral_const_mul,add_div,mul_div_assoc,setIntegral_const,smul_eq_mul]
  change 0.004*((∫ x in Ioi r, rightPiece 0 (x-r) ∂p.source)/tail p r)+
      tail p r*0.00008/tail p r = _
  change (∫ x in Ioi r, rightPiece 0 (x-r) ∂p.source)/tail p r = rightEffort p r 0 at ht
  rw [mul_div_cancel_left₀ _ (tpos p r).ne',ht]

def late (p : Parameters) (r s : ℝ) :=
  (Calc.rate p s-r)*(tail p s/tail p r)

theorem moment (hp : p.σ=5) (r s : ℝ) :
    (∫ x in Ioi s, x-r ∂p.source)/tail p r = late p r s := by
  rw [integral_sub (id_int p).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul,revenue hp]
  change (25*dens p s-tail p s*r)/tail p r = _
  unfold late Calc.rate
  have hs := tpos p s
  have hr := tpos p r
  field_simp


theorem late_mean (hp : p.σ=5) (hs : r ≤ u) (hd : 0.05 ≤ d+a) :
    (∫ x in Ioi u, envelope a d (x-r) ∂p.source)/tail p r ≤
      0.08*(a+0.01)*late p r u + 0.20*rightEffort p r (d+a-0.05) := by
  have ht := trial_right hp r (sub_nonneg.mpr hd)
  rw [conditional_formula] at ht
  change (∫ x in Ioi r, rightPiece (d+a-0.05) (x-r) ∂p.source)/tail p r =
    rightEffort p r (d+a-0.05) at ht
  have ha₁ : Integrable (fun x => x-r) p.source := (id_int p).sub (integrable_const r)
  have ha₂ := right_integrable p r (d+a-0.05)
  unfold envelope
  rw [integral_add (ha₁.const_mul _).integrableOn (ha₂.const_mul _).integrableOn,
    integral_const_mul,integral_const_mul,add_div,mul_div_assoc (0.08*(a+0.01):ℝ),
    mul_div_assoc (0.20:ℝ),moment hp]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ ht.le
  apply div_le_div_of_nonneg_right _ (tpos p r).le
  rw [Saving.split_tail ha₂ hs]
  exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

/-- On the early subinterval only a quadratic is paid. The linear term
starts at a selected knot in the second pass. -/
theorem average (hp : p.σ=5) (ha : 0 ≤ a) (ha' : a ≤ 8) (hd : d+a ≤ 8)
    (hd' : 0.05 ≤ d+a) (hV : V ≤ 1.60) (hv : V+0.000001 ≤ price d a)
    (r : ℝ) (hm : m ≤ 320) (he : Saving.knot m ≤ d) :
    Saving.Aupper p r V (savedCeil true V d (costs V d)) ≤
      (0.004*rightEffort p r 0+0.00008) +
      (0.08*(a+0.01)*late p r (r+Saving.knot m) + 0.20*rightEffort p r (d+a-0.05)) := by
  have hh := suffix hp ha ha' hv r hm
  rw [show Saving.knot 320 = 16 by norm_num [Saving.knot]] at hh
  obtain ⟨hi,he'⟩ := after_integral hp r V
  have hz : after p r V ≤ ∫ x in Ioi (r+16), envelope a d (x-r) ∂p.source := by
    rw [←he']
    apply setIntegral_mono_on hi.integrableOn (whole p r a d).integrableOn measurableSet_Ioi
    intro x hx
    exact tail_point ha hd hV (by linarith only [mem_Ioi.mp hx])
  have hp₁ := prefix_sum hp (costs V d) V r he
  have hp₂ : Saving.hats p r (savedCeil true V d (costs V d)) m ≤
      ∫ x in Ioi r, early (x-r) ∂p.source :=
    (le_add_of_nonneg_right (integral_nonneg fun _ => early_nonneg _)).trans hp₁
  have hp₃ := ((add_le_add le_rfl hz).trans hh).trans (add_le_add hp₂ le_rfl)
  unfold Saving.Aupper
  apply (div_le_div_of_nonneg_right hp₃ (tpos p r).le).trans
  rw [add_div,early_mean hp]
  exact add_le_add le_rfl (late_mean hp (le_add_of_nonneg_right (by unfold Saving.knot;positivity)) hd')

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second
end
end

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14FineGatePrefix
public import WitsBenchmark.V14FineGateRoute

@[expose] public section

open Finset
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate
open GateCount
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
set_option Elab.async false

set_option backward.isDefEq.respectTransparency false in
theorem congr_band (s t : ℕ) (b : Bool) (h₁ : s < 5 ↔ t < 5)
    (h₂ : s < 7 ↔ t < 7) (h₃ : s < 60 ↔ t < 60) : cells s b = cells t b := by
  ext x
  simp only [cells,mem_filter,endJ,accepted,capped,startUnits,cutUnits,h₁,h₂,h₃]

theorem included (s : ℕ) : cells s true ⊆ cells s false := by
  intro t ht
  obtain ⟨ha,hb,hc,_⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨ha,hb,hc,by simp⟩

theorem removed (s : ℕ) :
    #(cells s false \ cells s true) = #(cells s false) - #(cells s true) :=
  card_sdiff_of_subset (included s)

def limitOne (i j : ℕ) : ℕ :=
  if 8400+(if j < 120 then 9 else 10)*(j+1) < 50*i ∧
    92 < j ∧ j+76 ≤ i ∧ i < j+234 then 27 else 0

def limitTwo (s i j : ℕ) : ℕ :=
  if (i < j+100 → 50*s+5*i < 2838) ∧ 27*(i+1) < 27*j+lengthMilli s i then 22 else 0

theorem one (i j k : ℕ) : firstOK i j k ↔ k < limitOne i j := by
  unfold limitOne firstOK
  split_ifs <;> omega

theorem two (s i j k : ℕ) : secondOK s i j k ↔ k < limitTwo s i j := by
  unfold limitTwo secondOK
  split_ifs <;> omega

def lo (next : Bool) (s i j : ℕ) : ℕ :=
  max (max (lower i j) (levy i)) (if next then limitTwo s i j else limitOne i j)

def hi (next : Bool) (s i j : ℕ) : ℕ :=
  if next then min (upperN s i j) (limitOne i j) else upperN s i j

theorem band_iff (s i j k : ℕ) (next : Bool) :
    ((j,i,k) ∈ cells s true ∧
      (if next then firstOK i j k ∧ ¬ secondOK s i j k else ¬ firstOK i j k)) ↔
    j ∈ Ico (firstJ s) (endJ s) ∧ i ∈ Ico 101 480 ∧ k ∈ Ico (lo next s i j) (hi next s i j) := by
  have he : (j,i,k) ∈ cells s true ↔
      j ∈ Ico (firstJ s) (endJ s) ∧ i ∈ Ico 101 480 ∧ k < 160 ∧ accepted s i j k true := by
    constructor
    · intro ht
      have hp := first_possible ht
      simp only [cells,mem_filter,mem_product,mem_Ico,mem_range] at ht
      exact ⟨mem_Ico.mpr ⟨hp,ht.1.1.2⟩,mem_Ico.mpr ht.1.2.1,ht.1.2.2,ht.2⟩
    rintro ⟨hj,hi,hk,h⟩
    have hmin : 48 ≤ firstJ s := by unfold firstJ; split_ifs <;> decide
    simp only [cells,mem_filter,mem_product,mem_range]
    exact ⟨⟨mem_Ico.mpr ⟨hmin.trans (mem_Ico.mp hj).1,(mem_Ico.mp hj).2⟩,hi,hk⟩,h⟩
  rw [he,one,two]
  by_cases hg : i < 480
  · rw [in_slice s i j k true hg]
    cases next <;> simp only [lo,hi,mem_Ico,Bool.false_eq_true,if_false,if_true] <;> omega
  simp only [mem_Ico,hg,and_false,false_and]

/-- The interval is empty whenever this branch requires no proof for the pair. -/
def Scan (p : Parameters) (next : Bool) : Prop :=
  ∀ s < 124, ∀ j ∈ Ico (firstJ s) (endJ s), ∀ i ∈ Ico 101 480,
    ∀ k ∈ Ico (lo next s i j) (hi next s i j),
    ∀ (m L β ξ c : ℝ), RowCode s m L β ξ c →
    ∀ y w, ¬ Necessary p next s i j k m L β ξ c y w

theorem exact_scan (p : Parameters) (next : Bool) : Scan p next ↔ Remaining p next := by
  constructor
  · intro h s hs i j k hm hg
    obtain ⟨hj,hi,hk⟩ := (band_iff _ _ _ _ _).mp ⟨hm,hg⟩
    exact h s hs j hj i hi k hk
  intro h s hs j hj i hi k hk
  obtain ⟨hm,hg⟩ := (band_iff _ _ _ _ _).mpr ⟨hj,hi,hk⟩
  exact h s hs i j k hm hg
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate

/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.Main96Index
public import WitsBenchmark.Main94Barrier

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a p q : ℝ} {d : Mark} {s : Run}

/-- The previous switch may lie left of zero. The shift stops at zero
    in that case. -/
theorem shift_floor96 {w P : ℝ} (h0 : 0 ≤ w) (hw : w ≤ p-a)
    (hP : w ≤ P) (hp : P ≤ p) :
    2 * P * w - w^2 ≤ p^2 - (max a 0)^2 := by
  have h : max a 0 ≤ p-w := max_le (by linarith only [hw]) (by linarith only [hP,hp])
  have sq := pow_le_pow_left₀ (le_max_right a 0) h 2
  linarith only [sq,mul_le_mul_of_nonneg_right hp h0]

theorem origin_gap96 (ht : T ∈ classical.canonical)
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hg : μ T p q - μ T a p ∈ Icc (4.2:ℝ) 4.202) :
    p < (4363:ℝ)/400 := by
  have barrier := small_gap_barrier ht hpast he hw ha hp hq hn hm hg
  have width := (pair ht (hpast T ht) (canonical_main T ht) (he T ht) hw ha hp hq hn hm).1.growth
  apply lt_of_not_ge
  intro H
  have floor := shift_floor96 (by norm_num : (0:ℝ) ≤ 4.2) width.le (by norm_num) H
  linarith only [floor,barrier]

/-- Tests use the closed split interval. Cells meeting either endpoint
    of the central gap enclosure are retained. -/
def keep96 (d : Mark) : Prop := test96 d.row d.sub d.gap

theorem keep_actual96
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    Actual (fun y => ∀ d : Mark, d.tracks y → keep96 d) := by
  have hz : Actual (fun y => y.c ≤ 6.45 → central.holds y) :=
    close_stats (orientations_of_passages hpast) canonical_main he
  intro T ht a p q hw ha hp hq hn hm d hd
  have hc : (5*(d.row:ℝ)+d.sub)/400 ≤ p ∧ p ≤ (5*(d.row:ℝ)+d.sub+1)/400 := hd.2.1
  have hg : (2100+(d.gap:ℝ))/500 ≤ μ T p q - μ T a p ∧
      μ T p q - μ T a p ≤ (2101+(d.gap:ℝ))/500 := hd.2.2
  constructor
  · intro hl
    have lo : 5*(d.row:ℝ)+d.sub+1 ≤ 2580 := by
      exact_mod_cast (show 5*d.row+d.sub+1 ≤ 2580 by omega)
    have hz' := hz T ht a p q hw ha hp hq hn hm (by change p ≤ 6.45; linarith only [lo,hc.2])
    have H : 5.843 ≤ μ T p q - μ T a p ∧ μ T p q - μ T a p ≤ 7.572 := hz'.1
    constructor
    · by_contra he'
      have bad : (d.gap:ℝ) ≤ 820 := by exact_mod_cast (show d.gap ≤ 820 by omega)
      linarith only [H.1,hg.2,bad]
    · by_contra he'
      have bad : (1687:ℝ) ≤ d.gap := by exact_mod_cast (show 1687 ≤ d.gap by omega)
      linarith only [H.2,hg.1,bad]
  · intro h0
    rw [h0,Nat.cast_zero] at hg
    have hcut := origin_gap96 ht hpast he hw ha hp hq hn hm
      ⟨by linarith only [hg.1],by linarith only [hg.2]⟩
    have hlt : 5*(d.row:ℝ)+d.sub < 4363 := by linarith only [hc.1,hcut]
    exact_mod_cast hlt

def restrict96 (s : Run) : Run := {s with admitted := fun d => s.admitted d ∧ keep96 d}



def admitted96 (d : Mark) : Prop := old96 d.row d.sub d.gap ∧ keep96 d

theorem covered96
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    Actual (fun y => ∃ d : Mark, d.tracks y ∧ admitted96 d) := by
  intro T ht a p q hw ha hp hq hn hm
  obtain ⟨i,m,j,hi,hj⟩ := pressure_bins (orientations_of_passages hpast) canonical_main he
    T ht a p q hw ha hp hq hn hm
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hi
  have htk : Mark.tracks ⟨i,m,j⟩ (stats T a p q) := by
    refine ⟨⟨h₁,h₂,h₅⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      dsimp [splitCell,gapCell] <;> linarith only [h₃,h₄,h₆,h₇]
  exact ⟨⟨i,m,j⟩,htk,⟨h₁,h₂,h₅,h₈.1,h₈.2,hj⟩,
    keep_actual96 hpast he T ht a p q hw ha hp hq hn hm _ htk⟩



end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93

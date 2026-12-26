/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP85TallyTrialBins_M

@[expose] public section

namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option Elab.async false

def old96 (i m j : Nat) : Prop :=
  i < 2760 ∧ m < 5 ∧ j < 3950 ∧ firstCandidate i ≤ j ∧
  j ≤ lastCandidate i ∧ j ≤ pressureLast i

def test96 (i m j : Nat) : Prop :=
  (5*i+m < 2580 → 821 ≤ j ∧ j ≤ 1686) ∧
  (j=0 → 5*i+m < 4363)

theorem old_zero96 (i m : Nat) :
    old96 i m 0 ↔ m < 5 ∧ 516 ≤ i ∧ i < 1240 := by
  unfold old96 firstCandidate
  split
  · omega
  split
  · omega
  · have h : 200 ≤ max (max 200 ((103*i+320-120896)/320))
        (if i < 2571 then 0 else (23*i+80-20080)/80) :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    omega

/-- Exact characterization on the pressure-filtered index set before
    live-book and signed tests. The last subcell is included. -/
theorem removed96 (i m j : Nat) :
    old96 i m j ∧ ¬test96 i m j ↔
      m < 5 ∧ j=0 ∧ 4363 ≤ 5*i+m ∧ 5*i+m < 6200 := by
  constructor
  · rintro ⟨h,hn⟩
    have hc : 5*i+m < 2580 → 821 ≤ j ∧ j ≤ 1686 := by
      intro ht
      have hi : i < 516 := by omega
      have h₁ := h.2.2.2.1
      have h₂ := h.2.2.2.2.1
      rw [firstCandidate,if_pos hi] at h₁
      rw [lastCandidate,if_pos hi] at h₂
      exact ⟨h₁,h₂⟩
    have h0 : j=0 := by
      apply Classical.byContradiction
      intro hj
      exact hn ⟨hc,fun he => (hj he).elim⟩
    subst j
    have ho := (old_zero96 i m).mp h
    have hge : 4363 ≤ 5*i+m := Nat.le_of_not_gt (fun hz => hn ⟨hc,fun _ => hz⟩)
    omega
  · rintro ⟨hm,rfl,hl,hu⟩
    exact ⟨(old_zero96 i m).mpr (by omega), fun ht => (Nat.not_lt_of_ge hl) (ht.2 rfl)⟩

def decode96 (n : Fin 1837) : Nat × Nat × Nat :=
  ((4363+n.val)/5,(4363+n.val)%5,0)

theorem decode_removed96 (n : Fin 1837) :
    old96 (decode96 n).1 (decode96 n).2.1 (decode96 n).2.2 ∧
      ¬test96 (decode96 n).1 (decode96 n).2.1 (decode96 n).2.2 := by
  rw [removed96]
  refine ⟨Nat.mod_lt _ (by decide),rfl,?_,?_⟩ <;> simp only [decode96,Nat.div_add_mod] <;> omega

theorem decode_complete96 (i m j : Nat) (h : old96 i m j) (hn : ¬test96 i m j) :
    ∃ n : Fin 1837, decode96 n = (i,m,j) ∧ ∀ k : Fin 1837, decode96 k = (i,m,j) → k=n := by
  obtain ⟨hm,hj,hl,hu⟩ := (removed96 i m j).mp ⟨h,hn⟩
  refine ⟨⟨5*i+m-4363,by omega⟩,?_,?_⟩
  · simp only [decode96,Prod.mk.injEq]
    omega
  · intro k hk
    simp only [decode96,Prod.mk.injEq] at hk
    apply Fin.ext
    simp only
    omega

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93

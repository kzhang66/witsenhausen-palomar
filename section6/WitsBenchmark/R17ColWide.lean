/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17ColFuse
public import WitsBenchmark.E17ColTree_M

@[expose] public section

/-! E.17, force columns: one test for each gap. Claims that are weaker than those of a proved test follow from it. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rc
set_option autoImplicit false

/-- Field `j` of 48 bits, with bias. -/
def fd48 (v j : ℕ) : ℕ := Nat.land (Nat.shiftRight v (Nat.mul 48 j)) 281474976710655
/-- `a ≤ b` for the fields `j`, else `false`. -/
def fle (a b j : ℕ) (r : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false r (Nat.ble (fd48 a j) (fd48 b j))
/-- The seven claims `v` are weaker than `w`. -/
def weak (v w : ℕ) (r : Bool) : Bool :=
  fle v w 0 (fle w v 1 (fle v w 2 (fle w v 3 (fle v w 4 (fle w v 5 (fle w v 6 r))))))
/-- The claims `V` of the nodes `d..d+k-1` are weaker than the claims `W`. -/
def widen (V W d k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i r => weak (colV V i) (colV W (Nat.add d i)) r) k

theorem fle_ok {a b j : ℕ} {r : Bool} (h : fle a b j r = true) : claim a j ≤ claim b j ∧ r = true := by
  unfold fle at h
  rcases h₁ : Nat.ble (fd48 a j) (fd48 b j) with _|_ <;> rw [h₁] at h
  · exact absurd h Bool.false_ne_true
  refine ⟨?_,h⟩
  have h₂ := Nat.le_of_ble_eq_true h₁
  unfold claim
  rw [zd_sub,zd_sub]
  exact sub_le_sub_right (Int.ofNat_le.mpr h₂) _

theorem weak_ok {v w : ℕ} {r : Bool} (h : weak v w r = true) :
    (claim v 0 ≤ claim w 0 ∧ claim w 1 ≤ claim v 1 ∧ claim v 2 ≤ claim w 2 ∧ claim w 3 ≤ claim v 3 ∧
      claim v 4 ≤ claim w 4 ∧ claim w 5 ≤ claim v 5 ∧ claim w 6 ≤ claim v 6) ∧ r = true := by
  unfold weak at h
  obtain ⟨h₀,h⟩ := fle_ok h
  obtain ⟨h₁,h⟩ := fle_ok h
  obtain ⟨h₂,h⟩ := fle_ok h
  obtain ⟨h₃,h⟩ := fle_ok h
  obtain ⟨h₄,h⟩ := fle_ok h
  obtain ⟨h₅,h⟩ := fle_ok h
  obtain ⟨h₆,h⟩ := fle_ok h
  exact ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩,h⟩

theorem widen_ok {V W d : ℕ} : ∀ {k : ℕ}, widen V W d k = true → ∀ i < k, weak (colV V i) (colV W (d+i)) true = true
  | 0,_,i,hi => absurd hi (Nat.not_lt_zero _)
  | k+1,h,i,hi => by
    have h' : weak (colV V k) (colV W (d+k)) (widen V W d k) = true := h
    obtain ⟨-,r⟩ := weak_ok h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h₃|rfl
    · exact widen_ok r i h₃
    rw [r] at h'
    exact h'

theorem holds_mono {ρ ξ : Measure ℝ} {g t : ℝ} {v w : ℕ} (h : weak v w true = true)
    (c : (⟨claim w 0,claim w 1,claim w 2,claim w 3,claim w 4,claim w 5,claim w 6⟩ : IC).re.holds ρ ξ g t) :
    (⟨claim v 0,claim v 1,claim v 2,claim v 3,claim v 4,claim v 5,claim v 6⟩ : IC).re.holds ρ ξ g t := by
  obtain ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩,-⟩ := weak_ok h
  obtain ⟨⟨a₁,a₂⟩,⟨a₃,a₄⟩,⟨a₅,a₆⟩,a₇⟩ := c
  exact ⟨⟨(rd_mono h₀).trans a₁,a₂.trans (rd_mono h₁)⟩,⟨(rd_mono h₂).trans a₃,a₄.trans (rd_mono h₃)⟩,
    ⟨(rd_mono h₄).trans a₅,a₆.trans (rd_mono h₅)⟩,a₇.trans (rd_mono h₆)⟩

/-- One fast test proves its block. -/
theorem BOK.fast {R G : ℕ} {lo : ℤ} {a b n₀ V k : ℕ} (h : pieceJ R G lo a b n₀ V k = true) : BOK R G n₀ V k :=
  pieceF_ok (pieceN_ok (pieceJ_ok h))

/-- The wider claims follow from the test with the tightest ones. -/
theorem BOK.wide {R G N W K n V k : ℕ} (h : BOK R G N W K) (d : ℕ) (e : Nat.beq n (Nat.add N d) = true)
    (l : Nat.ble (Nat.add d k) K = true) (t : widen V W d k = true) : BOK R G n V k := by
  obtain rfl : n = N+d := Nat.eq_of_beq_eq_true e
  have l : d+k ≤ K := Nat.le_of_ble_eq_true l
  intro i hi ρ ξ _ _ hρ hξ g hg
  have a := h (d+i) (by omega) ρ ξ hρ hξ g hg
  rw [←Nat.add_assoc] at a
  exact holds_mono (widen_ok t i hi) a
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rc

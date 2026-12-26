/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.E17TabPass
public import WitsBenchmark.E17LightNum

@[expose] public section

/-! E.17, replacement table: the rows of `table'` as boxes of integers in units of `1/2097152000`
(the format of the light certificate, `IB` of E17LightNum), and the Boolean test which shows that a final integer book lies
inside the table. `reads_of_int` turns `Actual (hit book)` for such a book into the premise `actualReads` of the terminal. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate
open Outer.Ranking (Den)
open Outer.Ranking.Light (table' block0000 block0460 block0920 block1380 block1840 block2300)
set_option maxRecDepth 45000
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option autoImplicit false
variable {r : Outer.Ranking.Entry} {x : Cut} {Z W : IB} {f : ℕ → IB} {P : Outer.Ranking.Entry → Bool}

/-- The largest integer box inside row `r` of the table. The table says nothing on `dl` and on the lower end of `left`;
these faces are the ones of `broad`. -/
def boxOf (r : Outer.Ranking.Entry) : IB :=
  ⟨⟨(2100+(r.first:ℤ))*4194304,(2101+(r.last:ℤ))*4194304⟩,
    ⟨cup ((r.el:ℤ)*2097152000) ((Den:ℤ)*1000000)-2097152000,(r.eh:ℤ)*2097152000/((Den:ℤ)*1000000)-2097152000⟩,
    ⟨4299161600,12603883520⟩,
    ⟨cup ((r.dl:ℤ)*2097152000) ((Den:ℤ)*1000000),(r.dh:ℤ)*2097152000/((Den:ℤ)*1000000)⟩,
    ⟨8808038400,(r.lh:ℤ)*2097152000/((Den:ℤ)*1000000)⟩,
    ⟨cup ((r.rl:ℤ)*2097152000) ((Den:ℤ)*1000000),(r.rh:ℤ)*2097152000/((Den:ℤ)*1000000)⟩⟩

theorem den_unit : (0:ℤ) < (Den:ℤ)*1000000 := by unfold Den;positivity

theorem read_up (n : ℕ) : Outer.Ranking.read Den n ≤ 1000000*rd (cup ((n:ℤ)*2097152000) ((Den:ℤ)*1000000)) := by
  have h₀ : (0:ℝ) < (Den:ℝ) := by unfold Den;positivity
  have h := le_cup (n:=(n:ℤ)*2097152000) den_unit
  unfold rd Outer.Ranking.read
  push_cast at h
  rw [div_le_iff₀ (by positivity)] at h ⊢
  linarith only [h]
theorem read_down (n : ℕ) : 1000000*rd ((n:ℤ)*2097152000/((Den:ℤ)*1000000)) ≤ Outer.Ranking.read Den n := by
  have h₀ : (0:ℝ) < (Den:ℝ) := by unfold Den;positivity
  have h := floor_le (n:=(n:ℤ)*2097152000) den_unit
  unfold rd Outer.Ranking.read
  push_cast at h
  rw [le_div_iff₀ (by positivity)] at h ⊢
  linarith only [h]
theorem unit_one : rd 2097152000 = 1 := by unfold rd;norm_num

theorem covers_of (hc : (sourceCell r.index).has x.c)
    (a₁ : rd (boxOf r).gap.lo ≤ x.g) (a₂ : x.g ≤ rd (boxOf r).gap.hi)
    (b₁ : rd (boxOf r).off.lo ≤ x.e) (b₂ : x.e ≤ rd (boxOf r).off.hi)
    (d₁ : rd (boxOf r).dr.lo ≤ x.dr) (d₂ : x.dr ≤ rd (boxOf r).dr.hi) (l₂ : x.L ≤ rd (boxOf r).left.hi)
    (r₁ : rd (boxOf r).right.lo ≤ x.R) (r₂ : x.R ≤ rd (boxOf r).right.hi) : r.covers x := by
  obtain ⟨c₁,c₂⟩ := hc
  dsimp only [boxOf,sourceCell] at a₁ a₂ b₁ b₂ d₁ d₂ l₂ r₁ r₂ c₁ c₂
  rw [rd_sub,unit_one] at b₁ b₂
  have h₀ : (Den:ℝ) ≠ 0 := by unfold Den;positivity
  refine ⟨by linarith only [c₁],by linarith only [c₂],?_,?_,
    (by linarith only [b₁,read_up r.el] : Outer.Ranking.read Den r.el ≤ 1000000*(x.e+1)),
    (by linarith only [b₂,read_down r.eh] : 1000000*(x.e+1) ≤ Outer.Ranking.read Den r.eh),
    (by linarith only [d₁,read_up r.dl] : Outer.Ranking.read Den r.dl ≤ 1000000*x.dr),
    (by linarith only [d₂,read_down r.dh] : 1000000*x.dr ≤ Outer.Ranking.read Den r.dh),
    (by linarith only [l₂,read_down r.lh] : 1000000*x.L ≤ Outer.Ranking.read Den r.lh),
    (by linarith only [r₁,read_up r.rl] : Outer.Ranking.read Den r.rl ≤ 1000000*x.R),
    (by linarith only [r₂,read_down r.rh] : 1000000*x.R ≤ Outer.Ranking.read Den r.rh)⟩
  · unfold rd at a₁
    push_cast at a₁
    simp only [Outer.Ranking.Entry.box,Outer.Ranking.read,Nat.cast_mul,Nat.cast_add,mul_div_cancel_left₀ _ h₀]
    push_cast
    linarith only [a₁]
  unfold rd at a₂
  push_cast at a₂
  simp only [Outer.Ranking.Entry.box,Outer.Ranking.read,Nat.cast_mul,Nat.cast_add,mul_div_cancel_left₀ _ h₀]
  push_cast
  linarith only [a₂]

theorem box_covers (hc : (sourceCell r.index).has x.c) (h : (boxOf r).re.holds x) : r.covers x := by
  obtain ⟨⟨a₁,a₂⟩,⟨b₁,b₂⟩,_,⟨d₁,d₂⟩,⟨_,l₂⟩,⟨r₁,r₂⟩⟩ := h
  exact covers_of hc a₁ a₂ b₁ b₂ d₁ d₂ l₂ r₁ r₂

/-- `Z` is empty or lies in the row box `W`; the faces that the table does not have are not compared. -/
def inside (Z W : IB) : Bool :=
  !(Z.gap.live && (Z.off.live && (Z.dl.live && (Z.dr.live && (Z.left.live && Z.right.live))))) ||
    (Z.gap.sub W.gap && (Z.off.sub W.off && (Z.dr.sub W.dr && (decide (Z.left.hi ≤ W.left.hi) && Z.right.sub W.right))))

theorem inside_covers (hc : (sourceCell r.index).has x.c) (h : inside Z (boxOf r) = true) (hz : Z.re.holds x) :
    r.covers x := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hz
  simp only [inside,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_true] at h
  rcases h with h|⟨g₁,g₂,g₄,g₅,g₆⟩
  · rw [IS.live_ok (A:=Z.gap) h₁,IS.live_ok (A:=Z.off) h₂,IS.live_ok (A:=Z.dl) h₃,
      IS.live_ok (A:=Z.dr) h₄,IS.live_ok (A:=Z.left) h₅,IS.live_ok (A:=Z.right) h₆] at h
    exact absurd h (by decide)
  obtain ⟨a₁,a₂⟩ := IS.sub_ok g₁ h₁
  obtain ⟨b₁,b₂⟩ := IS.sub_ok g₂ h₂
  obtain ⟨d₁,d₂⟩ := IS.sub_ok g₄ h₄
  obtain ⟨r₁,r₂⟩ := IS.sub_ok g₆ h₆
  have l₂ : x.L ≤ rd Z.left.hi := h₅.2
  exact covers_of hc a₁ a₂ b₁ b₂ d₁ d₂ (l₂.trans (rd_mono (of_decide_eq_true g₅))) r₁ r₂

theorem all_table' (h₀ : block0000.all P = true) (h₁ : block0460.all P = true) (h₂ : block0920.all P = true)
    (h₃ : block1380.all P = true) (h₄ : block1840.all P = true) (h₅ : block2300.all P = true) : table'.all P = true := by
  unfold Outer.Ranking.Light.table'
  simp only [List.all_append,h₀,h₁,h₂,h₃,h₄,h₅,Bool.and_self]

/-- The final integer book `f` lies inside the replacement table. -/
def Ends (f : ℕ → IB) : Prop := table'.all (fun r => inside (f r.index) (boxOf r)) = true

theorem Ends.retained (h : Ends f) (hf : Actual (hit fun i => (f i).re)) : Actual Outer.Ranking.Light.Retained' := by
  intro T ht a p q hw ha hp hq hn hm
  obtain ⟨i,hi,hc,hx⟩ := hf T ht a p q hw ha hp hq hn hm
  obtain ⟨r,hr,rfl⟩ := Outer.Ranking.Light.has_row' i hi
  exact ⟨r,hr,inside_covers hc (List.all_eq_true.mp h r hr) hx⟩

/-- The replacement table itself as an integer book. -/
def target (i : ℕ) : IB :=
  match selectRow i table' with
  | none => ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
  | some r => boxOf r

theorem target_retained (hf : Actual (hit fun i => (target i).re)) : Actual Outer.Ranking.Light.Retained' := by
  intro T ht a p q hw ha hp hq hn hm
  obtain ⟨i,hi,hc,hx⟩ := hf T ht a p q hw ha hp hq hn hm
  obtain ⟨r,hr,hj,e⟩ := selectRow_found (Outer.Ranking.Light.has_row' i hi)
  subst hj
  simp only [target,e] at hx
  exact ⟨r,hr,box_covers hc hx⟩

/-- `Actual P` of the sweeps is the predicate `actually P` of the terminal. -/
theorem actually_of_actual {P : Cut → Prop} (h : Actual P) : InnerPaper.Near.actually P := h

/-- **The premise of the terminal from a final integer book.** -/
theorem reads_of_int (h : Ends f) (hf : Actual (hit fun i => (f i).re)) : InnerPaper.Near.actualReads :=
  InnerPaper.Near.reads_of_actualRetained' (actually_of_actual (h.retained hf))
theorem reads_of_target (hf : Actual (hit fun i => (target i).re)) : InnerPaper.Near.actualReads :=
  InnerPaper.Near.reads_of_actualRetained' (actually_of_actual (target_retained hf))

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
end

/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W10Asm
public import WitsBenchmark.WinNine_T

@[expose] public section

/-! **From the tests of one window to the window propositions of the registry version** (`Merge.WeakWindow`, `Merge.NearWindow`,
`Common.Shell.MotionWindow`, `TrialGrid.ArcWindow`), with the packed segment test. Copies of the theorems of `E19SiteWin`, `E19Run`,
`WinTable`, `WinRange`; only the segment premise changes. -/
namespace W10
open Finset
open W19 W19.Cube W19.Table
set_option autoImplicit false
set_option Elab.async false
open Wits.Gaussian (Parameters)
open Wits.Gaussian.V14.Outer (Arc.cuts Arc.cells Arc.argument Wide13.cuts Wide13.cells Wide13.argument
  Local13.cuts Local13.cells Local13.argument Rows.Twelve.matrix Lift.matrix)
open Wits.Gaussian.V14.Outer.Debit (phase)
open Wits.Gaussian.V14.Outer.Debit.Moving (shortSel longSel Short Long short_range)
open Wits.Gaussian.V14.Outer.Debit.Moving.Trial (shortTrial wideTrial localTrial short_grid wide_grid local_grid)
open Wits.Gaussian.V14.Outer.Debit.Moving.Zone (qentry arcInt wideInt arcLambda wideLambda extraction
  twelve_register wide_register local_register)
open W21 (SegsGood)
local notation "PanelM" => Wits.Gaussian.V14.MovingPanels.Panel
local notation "PTable" => Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Table

section tables
variable {p : Parameters} {T : Table} {P : Panel} {P' : PanelM} {segs : List Seg} {Ts : List Total}
  {sacc : ℕ → ℕ → List Q × ℕ × ℕ} {pacc : ℕ → Bool → ℕ → Q × ℕ} {gacc : ℕ → Bool → Q × ℕ}
  {LI : ℕ → ℕ → ℤ} {lam : ℕ → ℕ} {Z : ℕ → List Rec.Site} {wlo whi : ℕ → ℕ} {RL : ℕ → ℕ → ℤ}

/-- **Window `S k`** of the 12-cell family. -/
theorem short_table (hp : p.σ = 5) (k : Fin 32) (hT : T.shortOK k = true) (h₀ : T.testOK P 10 = true)
    (hc : ∀ i < T.m+1, T.cellOK P i = true) (hH : P.H = 125)
    (hside : ∀ i < T.m+1, T.sideOK P 60 i (massZ Z i) (devZ Z i) = true)
    (hcuts : T.cutsOK P lam wlo whi = true) (hlam : ∀ c : Fin 8, arcInt k c = lam c)
    (hP' : P'.lifts = (Wits.Gaussian.V14.MovingPanels.twelve k).lifts)
    (H : Cert T P P' shortSel segs Ts sacc pacc gacc LI lam Z wlo whi RL) (N : Fin 12 → ℝ → ℝ) (θ₀ : ℝ) :
    ∀ θ : ℝ, 3.355*k.val/32 ≤ θ → θ ≤ 3.355*(k.val+1)/32 → ∀ v : Fin 8 → ℝ, Short v →
      PTable p P' (arcLambda k) shortSel (shortTrial k θ v) θ N θ₀ 10 125 := by
  intro θ hl hr v hv
  simp only [W19.Table.shortOK,Bool.and_eq_true,Nat.beq_eq] at hT
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hT
  -- the window, as in `short_covers`
  have hpz : (phaseZ:ℝ) ≠ 0 := by
    unfold phaseZ
    norm_num
  have hz : |64000/3355*θ-(2*(k.val:ℝ)+1)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hw : T.Window (Arc.argument θ) θ (64000/3355*θ-(2*(k.val:ℝ)+1)) := by
    refine window_ok h₄ hz ?_ ?_
    · push_cast
      ring
    · have h₅ : Arc.argument θ = 2*θ/((phaseZ:ℝ)/10^17)-1 := by
        rw [phaseZ_eq,mul_div_cancel_right₀ _ (by positivity)]
        rfl
      rw [h₅]
      push_cast
      field_simp
      (try ring)
  obtain ⟨ha,hb⟩ := short_range k hl hr
  have hA : ∀ (i : Fin 12) (c : Fin 8), qentry P' i c = (Rows.Twelve.matrix k i c:ℝ)/2^T.lexp := by
    intro i c
    rw [h₂]
    have e : qentry P' i c = qentry (Wits.Gaussian.V14.MovingPanels.twelve k) i c := by
      unfold qentry Wits.Gaussian.V14.Outer.Debit.Moving.Zone.component
      rw [hP']
    rw [e]
    exact extraction _ _ _ (twelve_register k i c)
  have hj : Wits.Gaussian.V13.Flow.Joined (fam Arc.cuts Arc.cells shortSel (Rows.Twelve.matrix k) T.lexp
      (Arc.argument θ) v) := by
    rw [h₂]
    exact (short_grid ha hb k hv.cap).join
  have hl' : ∀ c, arcLambda k c = (lam c:ℝ)/Dk := fun c => by
    show (arcInt k c:ℝ)/_ = _
    rw [hlam c,Int.cast_natCast]
    rfl
  have h := family_table hp h₀ hc (holds_ok h₁) hw (cap_ok h₃ hv) hA hj hside hcuts hl' H N θ₀
  rw [h₂,hH] at h
  exact h

/-- **Window `Z 0`** of the local 13-cell family. -/
theorem local_table (hp : p.σ = 5) (hT : T.localOK = true) (h₀ : T.testOK P 11 = true)
    (hc : ∀ i < T.m+1, T.cellOK P i = true) (hH : P.H = 140)
    (hside : ∀ i < T.m+1, T.sideOK P 60 i (massZ Z i) (devZ Z i) = true)
    (hcuts : T.cutsOK P lam wlo whi = true)
    (hlam : ∀ c : Fin 11, Wits.Gaussian.V14.Outer.Debit.Common.rawScale c = lam c)
    (hP' : P'.lifts = Wits.Gaussian.V14.MovingPanels.panel_local_0.lifts)
    (H : Cert T P P' longSel segs Ts sacc pacc gacc LI lam Z wlo whi RL) (N : Fin 13 → ℝ → ℝ) (θ₀ : ℝ) :
    ∀ θ : ℝ, |θ-phase| ≤ 0.002 → ∀ v : Fin 11 → ℝ, Long v →
      PTable p P' Wits.Gaussian.V14.Outer.Debit.Common.lam longSel (localTrial θ v) (θ-phase) N θ₀ 11 140 := by
  intro θ hθ v hv
  simp only [W19.Table.localOK,Bool.and_eq_true,Nat.beq_eq] at hT
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hT
  have hz : |500*(θ-phase)| ≤ 1 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 500)]
    linarith
  have hw : T.Window (Local13.argument θ) (θ-phase) (500*(θ-phase)) := by
    refine window_ok h₄ hz ?_ ?_
    · push_cast
      ring
    · change (θ-phase)/0.004 = _
      push_cast
      ring
  have hA : ∀ (i : Fin 13) (c : Fin 11), qentry P' i c = (Lift.matrix i c:ℝ)/2^T.lexp := by
    intro i c
    rw [h₂]
    have e : qentry P' i c = qentry Wits.Gaussian.V14.MovingPanels.panel_local_0 i c := by
      unfold qentry Wits.Gaussian.V14.Outer.Debit.Moving.Zone.component
      rw [hP']
    rw [e]
    exact extraction _ _ _ (local_register i c)
  have hj : Wits.Gaussian.V13.Flow.Joined (fam Local13.cuts Local13.cells longSel Lift.matrix T.lexp
      (Local13.argument θ) v) := by
    rw [h₂]
    exact (local_grid hθ hv.cap).join
  have hl' : ∀ c, Wits.Gaussian.V14.Outer.Debit.Common.lam c = (lam c:ℝ)/Dk := fun c => by
    show (Wits.Gaussian.V14.Outer.Debit.Common.rawScale c:ℝ)/_ = _
    rw [hlam c,Int.cast_natCast]
    rfl
  have h := family_table hp h₀ hc (holds_ok h₁) hw (cap_ok h₃ hv) hA hj hside hcuts hl' H N θ₀
  rw [h₂,hH] at h
  exact h

/-- **The one wide window** `|θ-phase| ≤ 0.021`. -/
theorem near_table (hp : p.σ = 5) (k : Fin 4) (hT : T.nearOK = true) (h₀ : T.testOK P 11 = true)
    (hc : ∀ i < T.m+1, T.cellOK P i = true) (hH : P.H = 140)
    (hside : ∀ i < T.m+1, T.sideOK P 60 i (massZ Z i) (devZ Z i) = true)
    (hcuts : T.cutsOK P lam wlo whi = true) (hlam : ∀ c : Fin 11, wideInt k c = lam c)
    (hP' : P'.lifts = (Wits.Gaussian.V14.MovingPanels.thirteen k).lifts)
    (H : Cert T P P' longSel segs Ts sacc pacc gacc LI lam Z wlo whi RL) (N : Fin 13 → ℝ → ℝ) :
    ∀ θ : ℝ, |θ-phase| ≤ 0.021 → ∀ v : Fin 11 → ℝ, Long v →
      PTable p P' (wideLambda k) longSel (wideTrial θ v) (θ-phase) N θ 11 140 := by
  intro θ hθ' v hv
  simp only [W19.Table.nearOK,Bool.and_eq_true,Nat.beq_eq] at hT
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hT
  have hz : |1000/21*(θ-phase)| ≤ 1 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1000/21)]
    linarith only [hθ']
  have hw : T.Window (Wide13.argument θ) (θ-phase) (1000/21*(θ-phase)) := by
    refine window_ok h₄ hz ?_ ?_
    · push_cast
      ring
    · change (θ-phase)/0.16 = _
      push_cast
      ring
  have hθ : |θ-phase| ≤ 0.12 := hθ'.trans (by norm_num)
  have hA : ∀ (i : Fin 13) (c : Fin 11), qentry P' i c = (Lift.matrix i c:ℝ)/2^T.lexp := by
    intro i c
    rw [h₂]
    have e : qentry P' i c = qentry (Wits.Gaussian.V14.MovingPanels.thirteen k) i c := by
      unfold qentry Wits.Gaussian.V14.Outer.Debit.Moving.Zone.component
      rw [hP']
    rw [e]
    exact extraction _ _ _ (wide_register k i c)
  have hj : Wits.Gaussian.V13.Flow.Joined (fam Wide13.cuts Wide13.cells longSel Lift.matrix T.lexp
      (Wide13.argument θ) v) := by
    rw [h₂]
    exact (wide_grid hθ hv.cap).join
  have hl' : ∀ c, wideLambda k c = (lam c:ℝ)/Dk := fun c => by
    show (wideInt k c:ℝ)/_ = _
    rw [hlam c,Int.cast_natCast]
    rfl
  have h := family_table hp h₀ hc (holds_ok h₁) hw (cap_ok h₃ hv) hA hj hside hcuts hl' H N θ
  rw [h₂,hH] at h
  exact h
theorem span_table (hp : p.σ = 5) {w m W : ℤ} (hin : spanIn w m W = true) (r : Fin 32)
    (hT : T.spanOK w m W r = true) (h₀ : T.testOK P 10 = true)
    (hc : ∀ i < T.m+1, T.cellOK P i = true) (hH : P.H = 125)
    (hside : ∀ i < T.m+1, T.sideOK P 60 i (massZ Z i) (devZ Z i) = true)
    (hcuts : T.cutsOK P lam wlo whi = true) (hlam : ∀ c : Fin 8, arcInt r c = lam c)
    (hP' : P'.lifts = (Wits.Gaussian.V14.MovingPanels.twelve r).lifts)
    (H : Cert T P P' shortSel segs Ts sacc pacc gacc LI lam Z wlo whi RL) (N : Fin 12 → ℝ → ℝ) :
    ∀ θ : ℝ, |(W:ℝ)*θ-m| ≤ w → ∀ v : Fin 8 → ℝ, Short v →
      PTable p P' (arcLambda r) shortSel (shortTrial r θ v) θ N θ 10 125 := by
  intro θ hθ v hv
  obtain ⟨ha,hb⟩ := span_range hin hθ
  simp only [W19.Table.spanOK,Bool.and_eq_true,Nat.beq_eq] at hT
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hT
  unfold spanIn at hin
  obtain ⟨hW,hw₀,-,-⟩ := of_decide_eq_true hin
  have hpz : (phaseZ:ℝ) ≠ 0 := by
    unfold phaseZ
    norm_num
  have hW' : (W:ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have hw' : (0:ℝ) < w := by exact_mod_cast hw₀
  have hw'' : (w:ℝ) ≠ 0 := hw'.ne'
  have hz : |((W:ℝ)*θ-m)/w| ≤ 1 := by
    rw [abs_div,abs_of_pos hw',div_le_one hw']
    exact hθ
  have hw : T.Window (Arc.argument θ) θ (((W:ℝ)*θ-m)/w) := by
    refine window_ok h₄ hz ?_ ?_
    · field_simp
      (try ring)
    · have h₅ : Arc.argument θ = 2*θ/((phaseZ:ℝ)/10^17)-1 := by
        rw [phaseZ_eq,mul_div_cancel_right₀ _ (by positivity)]
        rfl
      rw [h₅]
      push_cast
      field_simp
      (try ring)
  have hA : ∀ (i : Fin 12) (c : Fin 8), qentry P' i c = (Rows.Twelve.matrix r i c:ℝ)/2^T.lexp := by
    intro i c
    rw [h₂]
    have e : qentry P' i c = qentry (Wits.Gaussian.V14.MovingPanels.twelve r) i c := by
      unfold qentry Wits.Gaussian.V14.Outer.Debit.Moving.Zone.component
      rw [hP']
    rw [e]
    exact extraction _ _ _ (twelve_register r i c)
  have hj : Wits.Gaussian.V13.Flow.Joined (fam Arc.cuts Arc.cells shortSel (Rows.Twelve.matrix r) T.lexp
      (Arc.argument θ) v) := by
    rw [h₂]
    exact (short_grid ha hb r hv.cap).join
  have hl' : ∀ c, arcLambda r c = (lam c:ℝ)/Dk := fun c => by
    show (arcInt r c:ℝ)/_ = _
    rw [hlam c,Int.cast_natCast]
    rfl
  have h := family_table hp h₀ hc (holds_ok h₁) hw (cap_ok h₃ hv) hA hj hside hcuts hl' H N θ
  rw [h₂,hH] at h
  exact h
end tables

/-! ### The runs -/
open Wits.Gaussian.V14.MovingPanels (own checked twelve thirteen panel_local_0 checkedNear checkedWeak)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate (node12 mid12 nodeWide nodeLocal)
open Wits.Gaussian.Reference (classical)
open Wits.Gaussian.V14.InnerPaper.Near (TrialGrid.ArcWindow)
open Wits.Gaussian.V14.Merge (WeakWindow NearWindow)
open Wits.Gaussian.V14.Outer.Debit.Common.Shell (MotionWindow)

/-- **The run of one window**: `WindowCore` with the packed segment test as the field `runs`. -/
structure Run {m n : ℕ} (P₀ : PanelM) (sel : Fin n → Fin m) (scale : Fin n → ℤ) (win : Table → Bool)
    (d H : ℕ) (mar : PanelM → Bool) (W : Win) (Ts : List Total) : Prop where
  head : W.headOK P₀ sel scale H = true
  window : win W.T = true
  table : W.T.testOK W.P d = true
  base : ∀ i < W.T.m+1, W.T.cellOK W.P i = true
  side : ∀ i < W.T.m+1, W.T.sideOK W.P 60 i (massZ W.Z i) (devZ W.Z i) = true
  weights : W.T.cutsOK W.P W.lam W.wlo W.whi = true
  chain : chainOK (-(57*W.P.H)) W.segs (57*W.P.H+1) = true
  runs : SegsGood W.P W.segs Ts
  acc : AccOK W.P W.segs Ts W.sacc W.pacc W.gacc
  sites : ∀ i < m+1, SitesN W.T W.P n W.LI W.lam W.sacc i (W.Z i)
  cuts : ∀ i < n, cutTest W.T W.P n W.LI W.lam W.pacc W.gacc W.wlo W.whi W.RL i = true
  record : ∀ i < n, recTest (own P₀ W.rows) n W.LI W.lam W.RL (allRows W.Z (m+1)) i = true
  margin : mar (own P₀ W.rows) = true

theorem Run.cert {m n d H : ℕ} {P₀ : PanelM} {sel : Fin n → Fin m} {scale : Fin n → ℤ} {win : Table → Bool}
    {mar : PanelM → Bool} {W : Win} {Ts : List Total} (h : Run P₀ sel scale win d H mar W Ts) :
    Cert W.T W.P (own P₀ W.rows) sel W.segs Ts W.sacc W.pacc W.gacc W.LI W.lam W.Z W.wlo W.whi W.RL := by
  obtain ⟨⟨h₁,h₂,h₃⟩,h₄,h₅,h₆⟩ := Win.head_ok h.head
  exact ⟨h.runs,h.chain,h₁ ▸ h₂,h.acc,h₄,h₃,h₆,fun c hc => (h₅ ⟨c,hc⟩).2,h.sites,h.cuts,h.record⟩

/-- Window `S k` of the first proof. -/
abbrev ArcRun (k : Fin 32) (W : Win) (Ts : List Total) : Prop :=
  Run (twelve k) shortSel (arcInt k) (fun T => T.shortOK k) 10 125 (fun P => checked P 8 236 728) W Ts
/-- A weak window: `F` eighths from the eighth `A`, lifts and scales of the old window `r`. -/
abbrev WeakRun (A F : ℕ) (r : Fin 32) (W : Win) (Ts : List Total) : Prop :=
  Run (twelve r) shortSel (arcInt r) (fun T => T.spanOK (3355*F) (3355*(2*A+F)) 512000 r) 10 125 (fun P => checkedWeak P 8) W Ts
/-- The wide window `|θ-phase| ≤ 0.021`. -/
abbrev NearRun (W : Win) (Ts : List Total) : Prop :=
  Run (thirteen 2) longSel (wideInt 2) (fun T => T.nearOK) 11 140 (fun P => checkedNear P 11) W Ts
/-- The motion window. -/
abbrev MotionRun (W : Win) (Ts : List Total) : Prop :=
  Run panel_local_0 longSel Wits.Gaussian.V14.Outer.Debit.Common.rawScale (fun T => T.localOK) 11 140 (fun P => checked P 11 431 911) W Ts

theorem Run.arc {k : Fin 32} {W : Win} {Ts : List Total} (h : ArcRun k W Ts) : TrialGrid.ArcWindow k W.rows := by
  obtain ⟨⟨h₁,-,-⟩,-,h₅,-⟩ := Win.head_ok h.head
  exact ⟨h.margin,short_table (P':=own (twelve k) W.rows) rfl k h.window h.table h.base h₁ h.side h.weights (fun c => (h₅ c).1) rfl
    h.cert node12 (mid12 k)⟩

theorem Run.weak {A F : ℕ} {r : Fin 32} {W : Win} {Ts : List Total} (h : WeakRun A F r W Ts)
    (hin : W19.Table.spanIn (3355*F) (3355*(2*A+F)) 512000 = true) : WeakWindow A F r W.rows := by
  obtain ⟨⟨h₁,-,-⟩,-,h₅,-⟩ := Win.head_ok h.head
  exact ⟨h.margin,span_table (P':=own (twelve r) W.rows) rfl hin r h.window h.table h.base h₁ h.side h.weights
    (fun c => (h₅ c).1) rfl h.cert node12⟩

theorem Run.near {W : Win} {Ts : List Total} (h : NearRun W Ts) : NearWindow W.rows := by
  obtain ⟨⟨h₁,-,-⟩,-,h₅,-⟩ := Win.head_ok h.head
  exact ⟨h.margin,near_table (P':=own (thirteen 2) W.rows) rfl 2 h.window h.table h.base h₁ h.side h.weights
    (fun c => (h₅ c).1) rfl h.cert nodeWide⟩

theorem Run.motion {W : Win} {Ts : List Total} (h : MotionRun W Ts) : MotionWindow W.rows := by
  obtain ⟨⟨h₁,-,-⟩,-,h₅,-⟩ := Win.head_ok h.head
  have hh := local_table (p:=classical) (P':=own panel_local_0 W.rows) rfl h.window h.table h.base h₁ h.side h.weights (fun c => (h₅ c).1) rfl
    h.cert nodeLocal Wits.Gaussian.V14.Outer.Debit.phase
  exact ⟨h.margin,fun θ hθ v hv => hh θ (hθ.trans (by norm_num)) v hv⟩

/-- The six intervals of the weak windows are admissible. -/
theorem weak_in : ∀ g : Fin 6, W19.Table.spanIn (3355*(Wits.Gaussian.V14.Merge.weak g).2.1)
    (3355*(2*(Wits.Gaussian.V14.Merge.weak g).1+(Wits.Gaussian.V14.Merge.weak g).2.1)) 512000 = true := by decide
/-- The run of the weak window `g` of the cover. -/
abbrev WeakRunAt (g : Fin 6) (W : Win) (Ts : List Total) : Prop :=
  WeakRun (Wits.Gaussian.V14.Merge.weak g).1 (Wits.Gaussian.V14.Merge.weak g).2.1 (Wits.Gaussian.V14.Merge.weak g).2.2 W Ts

/-! ### The four premises -/
/-- `hE` from six runs. -/
theorem weak_all (h : ∀ g : Fin 6, ∃ W Ts, WeakRunAt g W Ts) : ∀ g : Fin 6, ∃ rows,
    WeakWindow (Wits.Gaussian.V14.Merge.weak g).1 (Wits.Gaussian.V14.Merge.weak g).2.1 (Wits.Gaussian.V14.Merge.weak g).2.2 rows := fun g => by
  obtain ⟨W,Ts,h⟩ := h g
  exact ⟨_,Run.weak h (weak_in g)⟩
/-- `hL` from the runs of the old windows 30 and 31. -/
theorem late_arc (h₀ : ∃ W Ts, ArcRun 30 W Ts) (h₁ : ∃ W Ts, ArcRun 31 W Ts) : Wits.Gaussian.V14.Need.LateArc := by
  obtain ⟨W₀,T₀,h₀⟩ := h₀
  obtain ⟨W₁,T₁,h₁⟩ := h₁
  intro k hk
  have hk' : k = 30 ∨ k = 31 := by omega
  rcases hk' with rfl | rfl
  · exact ⟨_,Run.arc h₀⟩
  · exact ⟨_,Run.arc h₁⟩
end W10

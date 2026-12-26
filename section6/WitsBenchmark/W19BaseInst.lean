/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP70Table
public import WitsBenchmark.W19BaseFamily

@[expose] public section

/-! The trial families `shortTrial`, `wideTrial`, `localTrial` of the project are instances of the
generic family. On the cluster: replace `StubTrials` by `V14NewGramAbstractScan`. -/
namespace W19.Table
set_option autoImplicit false
set_option Elab.async false
open Wits.Gaussian.V14.Outer (Arc.cuts Arc.cells Arc.argument Wide13.cuts Wide13.cells Wide13.argument
  Local13.cuts Local13.cells Local13.argument Rows.Twelve.matrix Rows.Twelve.velocity Lift.matrix)
open Wits.Gaussian.V14.Outer.Debit (phase)
open Wits.Gaussian.V14.Outer.Debit.Moving (shortSel longSel Short Long)
open Wits.Gaussian.V14.Outer.Debit.Moving.Layer (longSpeed)
open Wits.Gaussian.V14.Outer.Debit.Moving.Trial (shortTrial wideTrial localTrial)

/-- `10^17*phase`. -/
def phaseZ : ℤ := 329462462351828166
theorem phaseZ_eq : (phaseZ:ℝ) = phase*10^17 := by
  unfold phaseZ phase
  norm_num

/-- The table is the one of the 12-cell family in window `k`. -/
noncomputable def shortOK (T : Table) (k : Fin 32) : Bool :=
  T.holds Arc.cuts Arc.cells shortSel (Rows.Twelve.matrix k) && Nat.beq T.lexp 87 &&
  T.capOK Rows.Twelve.velocity &&
  T.windowOK 3355 64000 (3355*(2*(k.val:ℤ)+1)) 64000 (6710*10^17) (64000*phaseZ)
    (6710*(2*(k.val:ℤ)+1)*10^17-64000*phaseZ) (64000*phaseZ)
/-- The table is the one of the wide 13-cell family in window `k`. -/
def wideOK (T : Table) (k : Fin 4) : Bool :=
  T.holds Wide13.cuts Wide13.cells longSel Lift.matrix && Nat.beq T.lexp 105 && T.capOK longSpeed &&
  T.windowOK 3 100 (6*(k.val:ℤ)-9) 100 3 16 (6*(k.val:ℤ)-9) 16
/-- The table is the one of the local 13-cell family. -/
def localOK (T : Table) : Bool :=
  T.holds Local13.cuts Local13.cells longSel Lift.matrix && Nat.beq T.lexp 105 && T.capOK longSpeed &&
  T.windowOK 1 500 0 1 1 2 0 1

variable {T : Table} {P : Panel} {a θ : ℝ} {d : ℕ}

/-- `shortTrial`: offset `θ`. The hypothesis `hA` holds for `A = qentry (MovingPanels.twelve k)` by
`Zone.extraction` and `Zone.twelve_register` (V14NewGramAbstractLift). -/
theorem short_covers (k : Fin 32) (hT : T.shortOK k = true) (h₀ : T.testOK P d = true)
    (hc : ∀ i < T.m+1, T.cellOK P i = true) (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32)
    {v : Fin 8 → ℝ} (hv : Short v) (ha : a ∈ Set.Icc (0:ℝ) 1) {A : Fin 12 → Fin 8 → ℝ}
    (hA : ∀ i c, A i c = (Rows.Twelve.matrix k i c:ℝ)/2^87) :
    T.Covers P (shortTrial k θ v) a θ A d := by
  unfold shortOK at hT
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hT
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hT
  replace h₂ := Nat.eq_of_beq_eq_true h₂
  have hp : (phaseZ:ℝ) ≠ 0 := by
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
      ring
  have h := family_ok h₀ hc (holds_ok h₁) hw (cap_ok h₃ hv) ha (A:=A) (by rw [h₂]; exact hA)
  rw [h₂] at h
  exact h

/-- `wideTrial`: offset `θ-phase`. The hypothesis `hA` holds for `A = qentry (MovingPanels.thirteen k)`
by `Zone.extraction` and `Zone.wide_register`. -/
theorem wide_covers (k : Fin 4) (hT : T.wideOK k = true) (h₀ : T.testOK P d = true)
    (hc : ∀ i < T.m+1, T.cellOK P i = true) (hl : phase-0.12+0.06*k.val ≤ θ)
    (hr : θ ≤ phase-0.12+0.06*(k.val+1)) {v : Fin 11 → ℝ} (hv : Long v) (ha : a ∈ Set.Icc (0:ℝ) 1)
    {A : Fin 13 → Fin 11 → ℝ} (hA : ∀ i c, A i c = (Lift.matrix i c:ℝ)/2^105) :
    T.Covers P (wideTrial θ v) a (θ-phase) A d := by
  unfold wideOK at hT
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hT
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hT
  replace h₂ := Nat.eq_of_beq_eq_true h₂
  have hz : |(100*(θ-phase)-(6*(k.val:ℝ)-9))/3| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hw : T.Window (Wide13.argument θ) (θ-phase) ((100*(θ-phase)-(6*(k.val:ℝ)-9))/3) := by
    refine window_ok h₄ hz ?_ ?_
    · push_cast
      ring
    · change (θ-phase)/0.16 = _
      push_cast
      ring
  have h := family_ok h₀ hc (holds_ok h₁) hw (cap_ok h₃ hv) ha (A:=A) (by rw [h₂]; exact hA)
  rw [h₂] at h
  exact h

/-- `localTrial`: offset `θ-phase`. The hypothesis `hA` holds for `A = qentry panel_local_0` by
`Zone.extraction` and `Zone.local_register`. -/
theorem local_covers (hT : T.localOK = true) (h₀ : T.testOK P d = true)
    (hc : ∀ i < T.m+1, T.cellOK P i = true) (hθ : |θ-phase| ≤ 0.002) {v : Fin 11 → ℝ} (hv : Long v)
    (ha : a ∈ Set.Icc (0:ℝ) 1) {A : Fin 13 → Fin 11 → ℝ} (hA : ∀ i c, A i c = (Lift.matrix i c:ℝ)/2^105) :
    T.Covers P (localTrial θ v) a (θ-phase) A d := by
  unfold localOK at hT
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hT
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hT
  replace h₂ := Nat.eq_of_beq_eq_true h₂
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
  have h := family_ok h₀ hc (holds_ok h₁) hw (cap_ok h₃ hv) ha (A:=A) (by rw [h₂]; exact hA)
  rw [h₂] at h
  exact h
end W19.Table

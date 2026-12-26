/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewActionsTrace
public import WitsBenchmark.V14BridgeConcrete61

@[expose] public section

/-! Section 6.3. Transfer the reference jumps to both sides of any canonical
    signal. The proof uses two distinct one-sided limits at each candidate
    switch. It does not require any candidate to have a jump a priori. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Central Arc.Ledger Trace
set_option maxHeartbeats 10000000
set_option maxRecDepth 14000
set_option Elab.async false
variable {d : Fin 12 → ℝ} {T : ℝ → ℝ} {θ : ℝ} {z : Fin 14 → ℝ}

def heightError : Fin 6 → ℝ := ![0.0005,0.0005,0.0005,0.0005,0.006,0.40]

theorem numerical_margin (i : Fin 6) :
    2 * traceError i + rounding i < heightError i ∧ heightError i < target i := by
  fin_cases i <;> norm_num [traceError,probeError,span,width,rounding,heightError,target,Matrix.cons_val]

theorem adjacent_gap (i : Fin 5) :
    target i.castSucc + heightError i.castSucc < target i.succ - heightError i.succ := by
  fin_cases i
  · change (6.3347:ℝ) + 0.0005 < 6.5099 - 0.0005
    norm_num
  · change (6.5099:ℝ) + 0.0005 < 6.8376 - 0.0005
    norm_num
  · change (6.8376:ℝ) + 0.0005 < 7.2878 - 0.0005
    norm_num
  · change (7.2878:ℝ) + 0.0005 < 7.833 - 0.006
    norm_num
  change (7.833:ℝ) + 0.006 < 8.45 - 0.40
  norm_num

def signedCut (d : Fin 12 → ℝ) (s : Bool) (i : Fin 6) := mirror s (location d s i)
def gain (T : ℝ → ℝ) (d : Fin 12 → ℝ) (s : Bool) (i : Fin 6) :=
  T (signedCut d s i) - leftSignal T (signedCut d s i)

theorem traces_actual (ht : T ∈ classical.canonical) (s : Bool) (r : ℝ) :
    ∃ u v : ℝ, Tendsto (outward T s) (𝓝[<] r) (𝓝 u) ∧
      Tendsto (outward T s) (𝓝[>] r) (𝓝 v) ∧ v-u = T (mirror s r)-leftSignal T (mirror s r) := by
  have hl (x : ℝ) : Tendsto T (𝓝[<] x) (𝓝 (leftSignal T x)) :=
    (Gain.target ht).inc.monotone.tendsto_nhdsLT _
  cases s
  · refine ⟨-T (-r),-leftSignal T (-r),?_,?_,?_⟩
    · exact ((ht.2.2 (-r)).comp (tendsto_neg_nhdsLT (a:=r))).neg
    · exact ((hl (-r)).comp (tendsto_neg_nhdsGT (a:=r))).neg
    simp only [mirror,Bool.false_eq_true,if_false]
    ring
  exact ⟨_,_,hl r,ht.2.2 r,rfl⟩

theorem height_table (ht : T ∈ classical.canonical) (hd : narrow d) (hc : clean T d)
    (s : Bool) (i : Fin 6) (hs : regular T d s i) :
    |gain T d s i - target i| < heightError i := by
  obtain ⟨u,v,hl,hr,he⟩ := traces_actual ht s (location d s i)
  obtain ⟨h₁,h₂⟩ := traces hd hc s i hs hl hr
  have hh := abs_le.mp (refHeight_error i)
  rw [gain,signedCut,←he,abs_lt]
  unfold refHeight at hh
  constructor <;> linarith only [(abs_lt.mp h₁).1,(abs_lt.mp h₁).2,
    (abs_lt.mp h₂).1,(abs_lt.mp h₂).2,hh.1,hh.2,(numerical_margin i).1]

def Results (T : ℝ → ℝ) (d : Fin 12 → ℝ) :=
  ∀ s, StrictMono (location d s) ∧ StrictMono (gain T d s) ∧
    ∀ i, 0 < location d s i ∧ location d s i < 49.4 ∧
      |signedCut d s i| = location d s i ∧ signedCut d s i ∈ Gain.jumps T ∧
      |location d s i - published i| < locationError i ∧
      |gain T d s i - target i| < heightError i

theorem both_sides (ht : T ∈ classical.canonical) (hd : narrow d) (hc : clean T d)
    (hs : ∀ s i, regular T d s i) : Results T d := by
  intro s
  have hh (i : Fin 6) := height_table ht hd hc s i (hs s i)
  refine ⟨location_order hd s,Fin.strictMono_iff_lt_succ.mpr ?_,?_⟩
  · intro i
    linarith only [(abs_lt.mp (hh i.castSucc)).2,(abs_lt.mp (hh i.succ)).1,adjacent_gap i]
  intro i
  obtain ⟨h₁,h₂⟩ := abs_le.mp (location_close hd s i)
  obtain ⟨ha,hb,hw⟩ := cut_range i
  have hp : 0 < location d s i := by linarith only [h₁,ha,hw]
  have hg : 0 < gain T d s i := by linarith only [(abs_lt.mp (hh i)).1,(numerical_margin i).2]
  exact ⟨hp,by linarith only [h₂,hb,hw],(mirror_abs _ _).trans (abs_of_pos hp),
    sub_pos.mp hg,location_table hd s i,hh i⟩

/-- Connect the two scalar estimates already used by the action proof to
    the distance and height table.  Regularity is required only on short
    open neighborhoods, and the two ends of a jump may be discontinuous. -/
theorem geometry_and_actions (ht : T ∈ classical.canonical)
    (hθ : |θ-Arc.pinned| < 9.685e-10) (hr : radius T θ z ≤ 2.344e-12)
    (hs : ∀ s i, regular T (Arc.offset θ (Arc.interior z)) s i) :
    Results T (Arc.offset θ (Arc.interior z)) ∧ conclusion T := by
  obtain ⟨hd,hc,ha⟩ := Arc.actions_of_geometry ht
    (Arc.label_correct hθ.le z) (Arc.index_meas _ _ _) hθ hr
  exact ⟨both_sides ht hd hc hs,ha⟩

end Wits.Gaussian.V14.Inward.Jumps

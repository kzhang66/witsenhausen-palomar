/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeStripInverse
public import WitsBenchmark.V14BridgeJointCharges_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b A : ℝ}

def upperTrace (T : ℝ → ℝ) (b : ℝ) := sSup (T '' Iio b)
def traces (T : ℝ → ℝ) (a b A : ℝ) :=
  A-0.57 ≤ T a ∧ upperTrace T b ≤ A+0.57 ∧ bending T (T a) (upperTrace T b)

theorem ordered_policy (ht : T ∈ classical.canonical) : Monotone T := by
  have h := (Remote.canonical_policy ht).opt
  exact monotone_iff_forall_lt.mpr (fun x y hx => ordered classical.Kpos hx (h x) (h y))

theorem trace_range (ht : T ∈ classical.canonical) (hx : x ∈ Ioo a b) :
    T x ∈ Icc (T a) (upperTrace T b) := by
  have hm := ordered_policy ht
  refine ⟨hm hx.1.le, le_csSup ?_ (mem_image_of_mem _ hx.2)⟩
  refine ⟨T b,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact hm (le_of_lt hu)

theorem trace_mass (ht : T ∈ classical.canonical) :
    ∀ᵐ y ∂Outer.Rows.cellLaw classical a b, T y ∈ Icc (T a) (upperTrace T b) := by
  rw [Outer.Rows.cellLaw,←Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall (fun _ h => trace_range ht h)

theorem central_width (hb : |θ-pinned| ≤ 0.00026) (hc : Moved c (refcut θ))
    (i : Fin 13) (hi : 3 ≤ i.val) (hj : i.val ≤ 9) :
    c i.succ - c i.castSucc ≤ 7.89 := by
  have hl : Cuts c :=
    (Outer.Local13.family (small_argument (hb.trans (by norm_num)))).cuts c hc
  have h : ∀ i : Fin 13, 3 ≤ i.val → i.val ≤ 9 →
      top i.succ - bottom i.castSucc ≤ 7890 := by decide +kernel
  have h₁ : (top i.succ:ℝ) - (bottom i.castSucc:ℝ) ≤ 7890 := by exact_mod_cast h i hi hj
  have h₂ := (hl i.succ).2
  have h₃ := (hl i.castSucc).1
  unfold Outer.Rows.coord at h₂ h₃
  linarith only [h₁,h₂,h₃]

theorem trace_diameter (ht : T ∈ classical.canonical) (h : traces T a b A)
    (hw : b-a ≤ 7.89) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    T x - T y ≤ 0.32875 := by
  rcases le_or_gt (T x) (T y) with he|he
  · linarith only [he]
  have hm := estimate ht h.2.2 (trace_range ht hy) (trace_range ht hx) he
  rw [state_identity ht,state_identity ht] at hm
  linarith only [hm,hx.2,hy.1,hw]

theorem trace_cell (ht : T ∈ classical.canonical) (h : traces T a b A)
    (hw : b-a ≤ 7.89) :
    Outer.Rows.Core (Outer.Rows.cellLaw classical a b) T A ∧ slope T a b := by
  refine ⟨?_,regular_cell ht (trace_mass ht) h.2.2⟩
  rw [Outer.Rows.Core,Outer.Rows.cellLaw,←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine ⟨?_,T '' Ioo a b,?_,?_⟩
  · rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall (fun y hy => ?_)
    have ht' := trace_range ht hy
    rw [abs_le]
    constructor <;> linarith only [ht'.1,ht'.2,h.1,h.2.1]
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (trace_diameter ht h hw hx hy).trans (by norm_num)
  · rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall (fun y hy => mem_image_of_mem _ hy)
end Wits.Gaussian.V14.Inward.Reach.Joint

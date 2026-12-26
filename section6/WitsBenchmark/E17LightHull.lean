/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17LightDens

@[expose] public section

/-! E.17, light route: reading the integer book. A proposed hull is compared with every row that
can contain the neighbouring cut; a dead row is ignored. Rows for negative cuts are mirrored. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false

variable {G : ℕ → IB} {V Z : IB} {x : Cut} {lo hi z : ℤ} {n i j r : ℕ}

/-- The real book of an integer book. -/
def real (G : ℕ → IB) : Book := fun i => (G i).re

def IB.flip (Z : IB) : IB := ⟨Z.gap,⟨-Z.off.hi,-Z.off.lo⟩,Z.dr,Z.dl,Z.right,Z.left⟩

theorem IB.flip_ok (h : Z.re.holds (mirror x)) : Z.flip.re.holds x := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  refine ⟨h₁,?_,h₄,h₃,h₆,h₅⟩
  have h₇ : rd Z.off.lo ≤ -x.e := h₂.1
  have h₈ : -x.e ≤ rd Z.off.hi := h₂.2
  constructor
  · change rd (-Z.off.hi) ≤ x.e
    rw [rd_neg];linarith only [h₈]
  change x.e ≤ rd (-Z.off.lo)
  rw [rd_neg];linarith only [h₇]

/-- `n` rows from `i` on pass the test `f`. -/
def scan (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,i => f i && scan f n (i+1)

theorem scan_ok {f : ℕ → Bool} : ∀ {n i : ℕ}, scan f n i = true → ∀ r, i ≤ r → r < i+n → f r = true := by
  intro n
  induction n with
  | zero => intro i _ r h₁ h₂;omega
  | succ n ih =>
    intro i h r h₁ h₂
    simp only [scan,Bool.and_eq_true] at h
    rcases h₁.eq_or_lt with rfl|h₃
    · exact h.1
    exact ih h.2 r h₃ (by omega)

/-- First row, and one more than the last row, that meets positions from `lo` to `hi`. -/
def rowLo (lo : ℤ) : ℕ := (cup lo 26214400-1).toNat
def rowHi (hi : ℤ) : ℕ := min 2760 (hi/26214400+1).toNat

theorem row_range (h₁ : rd lo ≤ x.c) (h₂ : x.c ≤ rd hi) (hi₀ : i < 2760) (h : (sourceCell i).has x.c) :
    rowLo lo ≤ i ∧ i < rowHi hi := by
  have a₁ : (i:ℝ)/80 ≤ x.c := h.1
  have a₂ : x.c ≤ ((i:ℝ)+1)/80 := h.2
  have b₁ : (i:ℤ)*26214400 ≤ hi := by
    have := a₁.trans h₂
    unfold rd at this
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)] at this
    have : (i:ℝ)*26214400 ≤ hi := by linarith only [this]
    exact_mod_cast this
  have b₂ : lo ≤ ((i:ℤ)+1)*26214400 := by
    have := h₁.trans a₂
    unfold rd at this
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)] at this
    have : (lo:ℝ) ≤ ((i:ℝ)+1)*26214400 := by linarith only [this]
    exact_mod_cast this
  have c₁ : (i:ℤ) ≤ hi/26214400 := (Int.le_ediv_iff_mul_le (by norm_num)).mpr b₁
  have c₂ : -((i:ℤ)+1) ≤ (-lo)/26214400 := (Int.le_ediv_iff_mul_le (by norm_num)).mpr (by linarith only [b₂])
  unfold rowLo rowHi cup
  omega

def reads (f : ℕ → Bool) (lo hi : ℤ) : Bool := scan f (rowHi hi-rowLo lo) (rowLo lo)

theorem reads_ok {f : ℕ → Bool} (h : reads f lo hi = true) (h₁ : rd lo ≤ x.c) (h₂ : x.c ≤ rd hi)
    (hi₀ : i < 2760) (hc : (sourceCell i).has x.c) : f i = true := by
  obtain ⟨a₁,a₂⟩ := row_range h₁ h₂ hi₀ hc
  exact scan_ok h i a₁ (by omega)

/-- `V` holds every state of the book with a position from `lo` to `hi`, also for negative cuts. -/
def backTest (G : ℕ → IB) (lo hi : ℤ) (V : IB) : Bool :=
  reads (fun i => (G i).done V) lo hi && reads (fun i => (G i).flip.done V) (-hi) (-lo)
/-- The same for the cut on the right; beyond 34.5 only the range of `dl` is known. -/
def frontTest (G : ℕ → IB) (lo hi : ℤ) (V : IB) : Bool :=
  reads (fun i => (G i).done V) lo hi &&
    decide (hi ≤ 72351744000 ∨ V.dl.lo ≤ 4299161600 ∧ 12603883520 ≤ V.dl.hi)

theorem hit_ok (h : reads (fun i => (G i).done V) lo hi = true) (h₁ : rd lo ≤ x.c) (h₂ : x.c ≤ rd hi)
    (hx : hit (real G) x) : V.re.holds x := by
  obtain ⟨i,hi₀,hc,hz⟩ := hx
  exact IB.done_ok (reads_ok h h₁ h₂ hi₀ hc) hz

theorem back_ok (h : backTest G lo hi V = true) (h₁ : rd lo ≤ x.c) (h₂ : x.c ≤ rd hi)
    (hx : EitherRay (hit (real G)) x) : V.re.holds x := by
  simp only [backTest,Bool.and_eq_true] at h
  rcases le_total 0 x.c with hc|hc
  · exact hit_ok h.1 h₁ h₂ (hx.1 hc)
  obtain ⟨i,hi₀,hc',hz⟩ := hx.2 hc
  have h₃ := reads_ok (x:=mirror x) h.2 (by rw [rd_neg];exact neg_le_neg h₂)
    (by rw [rd_neg];exact neg_le_neg h₁) hi₀ hc'
  exact IB.done_ok h₃ (IB.flip_ok hz)

theorem front_hit (h : frontTest G lo hi V = true) (h₁ : rd lo ≤ x.c) (h₂ : x.c ≤ rd hi)
    (hx : hit (real G) x) : V.re.holds x := by
  simp only [frontTest,Bool.and_eq_true] at h
  exact hit_ok h.1 h₁ h₂ hx

theorem front_dl (h : frontTest G lo hi V = true) (h₁ : rd lo ≤ x.c) (h₂ : x.c ≤ rd hi)
    (hx : Forward (hit (real G)) x) : V.dl.re.has x.dl := by
  rcases hx with ⟨_,_,hx⟩|⟨hc,hd⟩
  · exact (front_hit h h₁ h₂ hx).2.2.1
  simp only [frontTest,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h.2 with h₃|⟨h₃,h₄⟩
  · have := rd_mono h₃
    have e : rd 72351744000 = 34.5 := by norm_num [rd]
    linarith only [this,e,h₂,hc]
  have e₁ : rd 4299161600 = 2.05 := by norm_num [rd]
  have e₂ : rd 12603883520 = 6.01 := by norm_num [rd]
  exact ⟨(rd_mono h₃).trans (e₁.le.trans hd.1),hd.2.trans (e₂.ge.trans (rd_mono h₄))⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
end

/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14PhaseHessianUnpadded

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Phase.Hessian.LedgerGrid
open V13.FixedPath V11 V13.Flow Ellipse
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2000

/-- Signed midpoint and radius in units of 2⁻¹¹². -/
structure Band where
  m : ℤ
  r : ℤ

def Band.plus (a b : Band) : Band := ⟨a.m+b.m,a.r+b.r⟩
def Band.minus (a b : Band) : Band := ⟨a.m-b.m,a.r+b.r⟩
def Band.mag (a : Band) := |a.m|+a.r
def Band.ratio (a : Band) (p q : ℤ) : Band := ⟨a.m*p/q,a.r*|p|/q+2⟩
def InBand (a : Band) (x : ℝ) := |x*matrixUnit-a.m| ≤ a.r

variable {x y : ℝ} {a b : Band}

theorem InBand.plus (hx : InBand a x) (hy : InBand b y) :
    InBand (a.plus b) (x+y) := by
  simp only [InBand,Band.plus,Int.cast_add,add_mul,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem InBand.minus (hx : InBand a x) (hy : InBand b y) :
    InBand (a.minus b) (x-y) := by
  simp only [InBand,Band.minus,Int.cast_add,Int.cast_sub,sub_mul]
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hx hy)

theorem InBand.mag (hx : InBand a x) : |x| *matrixUnit ≤ (a.mag:ℝ) := by
  have hm := unit_positive
  rw [show |x| *(matrixUnit:ℝ) = |x*matrixUnit| by rw [abs_mul,abs_of_pos hm], Band.mag,Int.cast_add,Int.cast_abs]
  exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hx))

theorem round_bound (p : ℤ) {q : ℤ} (hq : 0 < q) :
    0 ≤ (p:ℝ)-((p/q:ℤ):ℝ)*q ∧ (p:ℝ)-((p/q:ℤ):ℝ)*q ≤ q := by
  have hr : 0 ≤ p%q ∧ p%q ≤ q :=
    ⟨Int.emod_nonneg _ hq.ne',(Int.emod_lt_of_pos _ hq).le⟩
  have hh : p-p/q*q=p%q := by rw [Int.emod_def,mul_comm]
  exact_mod_cast (show 0 ≤ p-p/q*q ∧ p-p/q*q ≤ q by rwa [hh])

theorem InBand.ratio (hx : InBand a x) (p : ℤ) {q : ℤ} (hq : 0 < q) :
    InBand (a.ratio p q) (x * p/q) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hm := round_bound (a.m*p) hq
  have hr := round_bound (a.r*|p|) hq
  rw [Int.cast_mul] at hm
  rw [Int.cast_mul,Int.cast_abs] at hr
  simp only [InBand,Band.ratio,Int.cast_add,Int.cast_ofNat]
  apply le_of_mul_le_mul_right _ hp
  have he (u : ℝ) : |u| *(q:ℝ) = |u*q| := by rw [abs_mul,abs_of_pos hp]
  rw [he,
    show (x*p/q*matrixUnit-((a.m*p/q:ℤ):ℝ))*q =
       (x*matrixUnit-a.m)*p + ((a.m:ℝ)*p-((a.m*p/q:ℤ):ℝ)*q) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hm.1]
  linarith only [mul_le_mul_of_nonneg_right hx (abs_nonneg (p:ℝ)),hm.2,hr.2]

def digitCentre (z : ℤ) := decode64 (word64 z) * (matrixUnit:ℤ) / (d430:ℤ)
def inputBand (z r : ℤ) : Band := ⟨digitCentre z,r⟩

theorem in_input {r z : ℤ} {e : ℝ} (hr : e*matrixUnit+1 ≤ (r:ℝ))
    (hx : |x-rounded64 z| ≤ e) : InBand (inputBand z r) x := by
  have hp := d430_pos
  have hh := round_bound (decode64 (word64 z)*(matrixUnit:ℤ))
    (show (0:ℤ)<d430 by norm_num [d430])
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast] at hh
  have he : |rounded64 z * matrixUnit - (digitCentre z:ℝ)| ≤ 1 := by
    rw [rounded64,val430,digitCentre,div_mul_eq_mul_div,div_sub' hp.ne',
      mul_comm (d430:ℝ) ((decode64 (word64 z) * (matrixUnit:ℤ) / (d430:ℤ):ℤ):ℝ),
      abs_div,abs_of_pos hp,abs_of_nonneg hh.1,div_le_iff₀ hp,one_mul]
    exact hh.2
  refine (abs_sub_le _ (rounded64 z*matrixUnit) _).trans ?_
  rw [← sub_mul,abs_mul,abs_of_pos unit_positive]
  exact (add_le_add (mul_le_mul_of_nonneg_right hx unit_positive.le) he).trans hr

def uCode (k : Fin 11) (s : Bool) :=
  if s then edgeU7 3 (adjacent k).succ (-1) else edgeU7 3 (adjacent k).castSucc 1

def xBand (k : Fin 11) := inputBand (edgeX7 3 (adjacent k)) (200011*(matrixUnit:ℤ)/10^8+2)
def uBand (k : Fin 11) (s : Bool) := inputBand (uCode k s) (23301*(matrixUnit:ℤ)/10^7+2)

def sideCell (k : Fin 11) (s : Bool) : Fin 13 :=
  if s then (adjacent k).succ else (adjacent k).castSucc

theorem edge_codes (k : Fin 11) (s : Bool) :
    let i := sideCell k s
    let z : ℝ := if s then -1 else 1
    sourceX i z = edgeX7 3 (adjacent k) ∧ sourceU i z = uCode k s := by
  have hx : sf430 (seam (τ7 3) (adjacent k)) = edgeX7 3 (adjacent k) := by
    rw [seam,end_eq,scaled _ _ scale7_pos,edgeX7]
  have hp : phaseCut (τ7 3) = cutRef := by rw [anchor3];exact funext switch_zero
  have hu (i : Fin 13) (t : ℤ) : sourceU i t = edgeU7 3 i t := by
    have hh := edgeU_eq 3 i t
    rw [anchor3,from_cell (by norm_num : |pinned-pinned| ≤ 0.000000035)] at hh
    exact hh
  cases s
  · have ht := hu (adjacent k).castSucc 1
    rw [Int.cast_one] at ht
    exact ⟨by change sourceX (adjacent k).castSucc 1 = _; rw [sourceX,←hp,(phase_endpoints _ _).1]; exact hx,ht⟩
  have ht := hu (adjacent k).succ (-1)
  rw [Int.cast_neg,Int.cast_one] at ht
  exact ⟨by change sourceX (adjacent k).succ (-1) = _; rw [sourceX,←hp,(phase_endpoints _ _).2]; exact hx,ht⟩

end Wits.Gaussian.V14.Phase.Hessian.LedgerGrid


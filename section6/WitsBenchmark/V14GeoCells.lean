/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInverse

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}

theorem gamma_zero : gamma 0 = 0 := by
  have ha : (0:ℝ) ∈ Icc (0:ℝ) 4.2 := by norm_num
  exact (gamma_unique ha).unique (gamma_spec ha) ⟨by norm_num,by simp [disp]⟩

theorem gamma_order : StrictMonoOn gamma (Icc 0 4.2) := by
  intro x hx y hy hxy
  obtain ⟨⟨h1,h2⟩,h3⟩ := gamma_spec hx
  obtain ⟨⟨h4,h5⟩,h6⟩ := gamma_spec hy
  exact (disp_mono.lt_iff_lt ⟨h1,by linarith⟩ ⟨h4,by linarith⟩).mp (by rwa [h3,h6])

def active (q D V : ℝ) :=
  q ∈ Icc (1.5:ℝ) 4.2 ∧ 3.2 < q+D ∧ 0 ≤ V ∧
    0.036*q^2 ≤ V+0.04*D^2 ∧ V+0.04*D^2 ≤ 0.16+0.04*q^2

theorem active_box {D V : ℝ} (h : active q D V) :
    D^2 ≤ q^2+4 ∧ D ∈ Ico (-3:ℝ) 5 ∧ q+D < 9 ∧ V ∈ Ico (0:ℝ) 0.96 := by
  obtain ⟨⟨h1,h2⟩,h3,h4,_,h5⟩ := h
  have h6 : D^2 ≤ q^2+4 := by linarith
  have h7 := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ q) h2 2
  have h8 : D < 4.8 := by nlinarith only [h6,h7]
  exact ⟨h6,⟨by linarith,by linarith⟩,by linarith,h4,by linarith [sq_nonneg D]⟩

def covered (q D V j α k : ℝ) :=
    j ∈ Icc (60:ℝ) 167 ∧ α ∈ Icc (-120:ℝ) 199 ∧ k ∈ Icc (0:ℝ) 95 ∧
    40*q ∈ Icc j (j+1) ∧ 40*D ∈ Icc α (α+1) ∧ 100*V ∈ Ico k (k+1) ∧
    (q ≥ 4.15 → 166 ≤ j) ∧ (V ≥ 0.32 → 32 ≤ k)

theorem lower_index {x : ℝ} {l r : ℤ} (hl : l ≤ x) (hr : x < r) :
    (⌊x⌋:ℝ) ∈ Icc (l:ℝ) (r-1:ℝ) ∧ x ∈ Ico (⌊x⌋:ℝ) (⌊x⌋+1:ℝ) := by
  have h1 : l ≤ ⌊x⌋ := Int.le_floor.mpr hl
  have h2 : ⌊x⌋ ≤ r-1 := Int.le_sub_one_of_lt (Int.floor_lt.mpr hr)
  exact ⟨⟨by exact_mod_cast h1,by exact_mod_cast h2⟩,Int.floor_le x,Int.lt_floor_add_one _⟩

theorem q_index (hq : q ∈ Icc (1.5:ℝ) 4.2) :
    ∃ j : ℤ, (j:ℝ) ∈ Icc (60:ℝ) 167 ∧ 40*q ∈ Icc (j:ℝ) (j+1) ∧ (q ≥ 4.15 → 166 ≤ (j:ℝ)) := by
  rcases hq.2.eq_or_lt with he|he
  · exact ⟨167,by norm_num,by rw [he];norm_num,by norm_num⟩
  obtain ⟨h1,h2,h3⟩ := lower_index (l:=60) (r:=168) (x:=40*q)
    (by norm_num;linarith [hq.1]) (by norm_num;linarith)
  norm_num at h1
  refine ⟨⌊40*q⌋,h1,⟨h2,h3.le⟩,fun hh => ?_⟩
  have hx : (166:ℤ) ≤ ⌊40*q⌋ := Int.le_floor.mpr (by norm_num;linarith)
  exact_mod_cast hx

theorem cover {D V : ℝ} (h : active q D V) :
    ∃ j α k : ℤ, covered q D V j α k := by
  obtain ⟨_,hD,_,hV⟩ := active_box h
  obtain ⟨j,h1,h2,h3⟩ := q_index h.1
  obtain ⟨h4,h5,h6⟩ := lower_index (l:=-120) (r:=200) (x:=40*D)
    (by norm_num;linarith [hD.1]) (by norm_num;linarith [hD.2])
  obtain ⟨h7,h8⟩ := lower_index (l:=0) (r:=96) (x:=100*V)
    (by norm_num;linarith [hV.1]) (by norm_num;linarith [hV.2])
  norm_num at h4 h7
  refine ⟨j,⌊40*D⌋,⌊100*V⌋,h1,h4,⟨by exact_mod_cast h7.1,h7.2⟩,h2,⟨h5,h6.le⟩,h8,h3,?_⟩
  intro hh
  have hx : (32:ℤ) ≤ ⌊100*V⌋ := Int.le_floor.mpr (by norm_num;linarith)
  exact_mod_cast hx

def retained (j α k : ℝ) :=
  let p := max (max 0 α) (-α-1)
  let z := max |α| |α+1|
  128 ≤ j+α+2 ∧ j+α ≤ 360 ∧ 10*(400*(k+1)+z^2) ≥ 9*j^2 ∧ 400*k+p^2 ≤ 6400+(j+1)^2

theorem retain {D V j α k : ℝ} (h : active q D V) (hc : covered q D V j α k) :
    retained j α k := by
  have h9d := (active_box h).2.2.1
  obtain ⟨_,hd,_,hl,hu⟩ := h
  obtain ⟨⟨hj,_⟩,_,_,⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩,_⟩ := hc
  have h7 : max (max 0 α) (-α-1) ≤ |40*D| :=
    max_le (max_le (abs_nonneg _) (h3.trans (le_abs_self _)))
      (le_trans (by linarith : -α-1 ≤ -(40*D)) (neg_le_abs _))
  have h8 : |40*D| ≤ max |α| |α+1| :=
    abs_le.mpr ⟨by linarith [le_max_left |α| |α+1|,neg_le_abs α],
      h4.trans ((le_abs_self _).trans (le_max_right ..))⟩
  have h9 := pow_le_pow_left₀ (abs_nonneg _) h8 2
  have h10 := pow_le_pow_left₀ (by simp : (0:ℝ) ≤ max (max 0 α) (-α-1)) h7 2
  rw [sq_abs] at h9 h10
  exact ⟨by linarith, by linarith,
    by linarith only [h9,hl,h6,pow_le_pow_left₀ (by linarith : 0 ≤ j) h1 2],
    by linarith only [h10,hu,h5,pow_le_pow_left₀ (by linarith : 0 ≤ 40*q) h2 2]⟩

def excluded (j α k : ℝ) :=
    j+α ≤ 184 ∨ 324 ≤ j+α ∨ (j+α)/40-gamma ((j+1)/40) ≤ 4.20 ∨
    j ≤ 86 ∨ 166 ≤ j ∨ 32 ≤ k

theorem safe_outcome {D V j α k : ℝ} (hc : covered q D V j α k) (he : ¬excluded j α k) :
    q ∈ Ioo (2.15:ℝ) 4.15 ∧ q+D ∈ Ioo (4.60:ℝ) 8.15 ∧ 0 < D ∧
    V < 0.32 ∧ 4.20 < q+D-gamma q := by
  obtain ⟨⟨hj,hj'⟩,_,_,⟨h1,h2⟩,⟨h3,h4⟩,⟨_,_⟩,ht,hv⟩ := hc
  unfold excluded at he
  push_neg at he
  obtain ⟨h7,h8,h9,h10,h11,h12⟩ := he
  have h13 := lt_of_not_ge (fun hh => (not_le_of_gt h11) (ht hh))
  have h14 := gamma_order.monotoneOn
    (show q ∈ Icc (0:ℝ) 4.2 by constructor <;> linarith)
    (show (j+1)/40 ∈ Icc (0:ℝ) 4.2 by constructor <;> linarith)
    (show q ≤ (j+1)/40 by linarith)
  exact ⟨⟨by linarith,h13⟩,⟨by linarith,by linarith⟩,by linarith,
    lt_of_not_ge (fun hh => (not_le_of_gt h12) (hv hh)),by linarith⟩

end Wits.Gaussian.V14.Geo

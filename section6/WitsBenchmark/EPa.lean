/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EO0
public import WitsBenchmark.EO1
public import WitsBenchmark.EO2
public import WitsBenchmark.EO3

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 200000
/-! Endpoint matrix, part 27: the 26 sides, and the sums over the whole grid. -/
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
variable {m u : Fin 13 → Fin 48 → ℝ} {UL UR : Fin 13 → ℝ}
/-- the cells of the two slots of a side; 13: none -/
def cel (sd p : Nat) : Nat := List.getD [0,13,0,1,0,1,1,2,1,2,2,3,2,3,3,4,3,4,4,5,4,5,5,6,5,6,6,7,6,7,7,8,7,8,8,9,8,9,9,10,9,10,10,11,10,11,11,12,11,12,12,13] (Nat.add (Nat.mul 2 sd) p) 13
def Bk (sd : ℕ) : Finset ℕ := if sd = 0 then {1} else if sd = 25 then {26} else {2*((sd+1)/2),2*((sd+1)/2)+1}
def fc (m u : Fin 13 → Fin 48 → ℝ) (UL UR : Fin 13 → ℝ) (n ν : ℕ) : Fin 3 → ℝ := if h : n < 13 then fnc m u Mr UL UR (yN ν) ⟨n,h⟩ else 0
def Fs (m u : Fin 13 → Fin 48 → ℝ) (UL UR : Fin 13 → ℝ) (sd ν : ℕ) : Fin 6 → ℝ := f2 (fc m u UL UR (cel sd 0) ν) (fc m u UL UR (cel sd 1) ν)
theorem side0x (h : Mot m u UL UR) : Side m u 0 0 (Bk 0) (Fs m u UL UR 0) := by
  rw [show Bk 0 = {1} from rfl]
  exact side1 (K:=kb0) (w:=0) (sf:=1) (s:=-1) (by norm_num) (by norm_num) (blk0 h).1 (by decide +kernel)
theorem side1x (h : Mot m u UL UR) : Side m u 0 1 (Bk 1) (Fs m u UL UR 1) := by
  rw [show Bk 1 = {2,3} from rfl]
  exact side2 (K:=kb1) (K':=kb2) (w:=0) (sf:=0) (s:=1) (by norm_num) (by norm_num) (by norm_num) (blk1 h).1 (blk2 h).1 (by decide +kernel)
theorem side2x (h : Mot m u UL UR) : Side m u 1 2 (Bk 2) (Fs m u UL UR 2) := by
  rw [show Bk 2 = {2,3} from rfl]
  exact side2 (K:=kb1) (K':=kb2) (w:=1) (sf:=1) (s:=-1) (by norm_num) (by norm_num) (by norm_num) (blk1 h).2.1 (blk2 h).2.1 (by decide +kernel)
theorem side3x (h : Mot m u UL UR) : Side m u 1 3 (Bk 3) (Fs m u UL UR 3) := by
  rw [show Bk 3 = {4,5} from rfl]
  exact side2 (K:=kb3) (K':=kb4) (w:=0) (sf:=0) (s:=1) (by norm_num) (by norm_num) (by norm_num) (blk3 h).1 (blk4 h).1 (by decide +kernel)
theorem side4x (h : Mot m u UL UR) : Side m u 2 4 (Bk 4) (Fs m u UL UR 4) := by
  rw [show Bk 4 = {4,5} from rfl]
  exact side2 (K:=kb3) (K':=kb4) (w:=1) (sf:=1) (s:=-1) (by norm_num) (by norm_num) (by norm_num) (blk3 h).2.1 (blk4 h).2.1 (by decide +kernel)
theorem side5x (h : Mot m u UL UR) : Side m u 2 5 (Bk 5) (Fs m u UL UR 5) := by
  rw [show Bk 5 = {6,7} from rfl]
  exact side2 (K:=kb5) (K':=kb6) (w:=0) (sf:=0) (s:=1) (by norm_num) (by norm_num) (by norm_num) (blk5 h).1 (blk6 h).1 (by decide +kernel)
theorem side6x (h : Mot m u UL UR) : Side m u 3 6 (Bk 6) (Fs m u UL UR 6) := by
  rw [show Bk 6 = {6,7} from rfl]
  exact side2 (K:=kb5) (K':=kb6) (w:=1) (sf:=1) (s:=-1) (by norm_num) (by norm_num) (by norm_num) (blk5 h).2.1 (blk6 h).2.1 (by decide +kernel)
theorem side7x (h : Mot m u UL UR) : Side m u 3 7 (Bk 7) (Fs m u UL UR 7) := by
  rw [show Bk 7 = {8,9} from rfl]
  exact side2 (K:=kb7) (K':=kb8) (w:=0) (sf:=0) (s:=1) (by norm_num) (by norm_num) (by norm_num) (blk7 h).1 (blk8 h).1 (by decide +kernel)
theorem side8x (h : Mot m u UL UR) : Side m u 4 8 (Bk 8) (Fs m u UL UR 8) := by
  rw [show Bk 8 = {8,9} from rfl]
  exact side2 (K:=kb7) (K':=kb8) (w:=1) (sf:=1) (s:=-1) (by norm_num) (by norm_num) (by norm_num) (blk7 h).2.1 (blk8 h).2.1 (by decide +kernel)
theorem side9x (h : Mot m u UL UR) : Side m u 4 9 (Bk 9) (Fs m u UL UR 9) := by
  rw [show Bk 9 = {10,11} from rfl]
  exact side2 (K:=kb9) (K':=kb10) (w:=0) (sf:=0) (s:=1) (by norm_num) (by norm_num) (by norm_num) (blk9 h).1 (blk10 h).1 (by decide +kernel)
theorem side10x (h : Mot m u UL UR) : Side m u 5 10 (Bk 10) (Fs m u UL UR 10) := by
  rw [show Bk 10 = {10,11} from rfl]
  exact side2 (K:=kb9) (K':=kb10) (w:=1) (sf:=1) (s:=-1) (by norm_num) (by norm_num) (by norm_num) (blk9 h).2.1 (blk10 h).2.1 (by decide +kernel)
theorem side11x (h : Mot m u UL UR) : Side m u 5 11 (Bk 11) (Fs m u UL UR 11) := by
  rw [show Bk 11 = {12,13} from rfl]
  exact side2 (K:=kb11) (K':=kb12) (w:=0) (sf:=0) (s:=1) (by norm_num) (by norm_num) (by norm_num) (blk11 h).1 (blk12 h).1 (by decide +kernel)
theorem side12x (h : Mot m u UL UR) : Side m u 6 12 (Bk 12) (Fs m u UL UR 12) := by
  rw [show Bk 12 = {12,13} from rfl]
  exact side2 (K:=kb11) (K':=kb12) (w:=1) (sf:=1) (s:=-1) (by norm_num) (by norm_num) (by norm_num) (blk11 h).2.1 (blk12 h).2.1 (by decide +kernel)
theorem side13x (h : Mot m u UL UR) : Side m u 6 13 (Bk 13) (Fs m u UL UR 13) := by
  rw [show Bk 13 = {14,15} from rfl]
  exact side2 (K:=kb13) (K':=kb14) (w:=0) (sf:=0) (s:=1) (by norm_num) (by norm_num) (by norm_num) (blk13 h).1 (blk14 h).1 (by decide +kernel)
theorem side14x (h : Mot m u UL UR) : Side m u 7 14 (Bk 14) (Fs m u UL UR 14) := by
  rw [show Bk 14 = {14,15} from rfl]
  exact side2 (K:=kb13) (K':=kb14) (w:=1) (sf:=1) (s:=-1) (by norm_num) (by norm_num) (by norm_num) (blk13 h).2.1 (blk14 h).2.1 (by decide +kernel)
theorem side15x (h : Mot m u UL UR) : Side m u 7 15 (Bk 15) (Fs m u UL UR 15) := by
  rw [show Bk 15 = {16,17} from rfl]
  exact side2 (K:=kb15) (K':=kb16) (w:=0) (sf:=0) (s:=1) (by norm_num) (by norm_num) (by norm_num) (blk15 h).1 (blk16 h).1 (by decide +kernel)
theorem side16x (h : Mot m u UL UR) : Side m u 8 16 (Bk 16) (Fs m u UL UR 16) := by
  rw [show Bk 16 = {16,17} from rfl]
  exact side2 (K:=kb15) (K':=kb16) (w:=1) (sf:=1) (s:=-1) (by norm_num) (by norm_num) (by norm_num) (blk15 h).2.1 (blk16 h).2.1 (by decide +kernel)
theorem side17x (h : Mot m u UL UR) : Side m u 8 17 (Bk 17) (Fs m u UL UR 17) := by
  rw [show Bk 17 = {18,19} from rfl]
  exact side2 (K:=kb17) (K':=kb18) (w:=0) (sf:=0) (s:=1) (by norm_num) (by norm_num) (by norm_num) (blk17 h).1 (blk18 h).1 (by decide +kernel)
theorem side18x (h : Mot m u UL UR) : Side m u 9 18 (Bk 18) (Fs m u UL UR 18) := by
  rw [show Bk 18 = {18,19} from rfl]
  exact side2 (K:=kb17) (K':=kb18) (w:=1) (sf:=1) (s:=-1) (by norm_num) (by norm_num) (by norm_num) (blk17 h).2.1 (blk18 h).2.1 (by decide +kernel)
theorem side19x (h : Mot m u UL UR) : Side m u 9 19 (Bk 19) (Fs m u UL UR 19) := by
  rw [show Bk 19 = {20,21} from rfl]
  exact side2 (K:=kb19) (K':=kb20) (w:=0) (sf:=0) (s:=1) (by norm_num) (by norm_num) (by norm_num) (blk19 h).1 (blk20 h).1 (by decide +kernel)
theorem side20x (h : Mot m u UL UR) : Side m u 10 20 (Bk 20) (Fs m u UL UR 20) := by
  rw [show Bk 20 = {20,21} from rfl]
  exact side2 (K:=kb19) (K':=kb20) (w:=1) (sf:=1) (s:=-1) (by norm_num) (by norm_num) (by norm_num) (blk19 h).2.1 (blk20 h).2.1 (by decide +kernel)
theorem side21x (h : Mot m u UL UR) : Side m u 10 21 (Bk 21) (Fs m u UL UR 21) := by
  rw [show Bk 21 = {22,23} from rfl]
  exact side2 (K:=kb21) (K':=kb22) (w:=0) (sf:=0) (s:=1) (by norm_num) (by norm_num) (by norm_num) (blk21 h).1 (blk22 h).1 (by decide +kernel)
theorem side22x (h : Mot m u UL UR) : Side m u 11 22 (Bk 22) (Fs m u UL UR 22) := by
  rw [show Bk 22 = {22,23} from rfl]
  exact side2 (K:=kb21) (K':=kb22) (w:=1) (sf:=1) (s:=-1) (by norm_num) (by norm_num) (by norm_num) (blk21 h).2.1 (blk22 h).2.1 (by decide +kernel)
theorem side23x (h : Mot m u UL UR) : Side m u 11 23 (Bk 23) (Fs m u UL UR 23) := by
  rw [show Bk 23 = {24,25} from rfl]
  exact side2 (K:=kb23) (K':=kb24) (w:=0) (sf:=0) (s:=1) (by norm_num) (by norm_num) (by norm_num) (blk23 h).1 (blk24 h).1 (by decide +kernel)
theorem side24x (h : Mot m u UL UR) : Side m u 12 24 (Bk 24) (Fs m u UL UR 24) := by
  rw [show Bk 24 = {24,25} from rfl]
  exact side2 (K:=kb23) (K':=kb24) (w:=1) (sf:=1) (s:=-1) (by norm_num) (by norm_num) (by norm_num) (blk23 h).2.1 (blk24 h).2.1 (by decide +kernel)
theorem side25x (h : Mot m u UL UR) : Side m u 12 25 (Bk 25) (Fs m u UL UR 25) := by
  rw [show Bk 25 = {26} from rfl]
  exact side1 (K:=kb25) (w:=0) (sf:=0) (s:=1) (by norm_num) (by norm_num) (blk25 h).1 (by decide +kernel)
theorem side_all (h : Mot m u UL UR) (i : Fin 13) (e : Fin 2) : Side m u i (2*i+e) (Bk (2*i+e)) (Fs m u UL UR (2*i+e)) := by
  fin_cases i <;> fin_cases e
  · exact side0x h
  · exact side1x h
  · exact side2x h
  · exact side3x h
  · exact side4x h
  · exact side5x h
  · exact side6x h
  · exact side7x h
  · exact side8x h
  · exact side9x h
  · exact side10x h
  · exact side11x h
  · exact side12x h
  · exact side13x h
  · exact side14x h
  · exact side15x h
  · exact side16x h
  · exact side17x h
  · exact side18x h
  · exact side19x h
  · exact side20x h
  · exact side21x h
  · exact side22x h
  · exact side23x h
  · exact side24x h
  · exact side25x h
theorem sup_all (h : Mot m u UL UR) : Sup m u Mr UL UR := by
  intro b hb c hc
  have h0 : ∀ c : Fin 13, nr (13*0+c) ≠ 1 := by decide +kernel
  have h27 : ∀ c : Fin 13, nr (13*27+c) ≠ 1 := by decide +kernel
  interval_cases b
  · exact absurd hc (h0 c)
  · exact supb0 h c hc
  · exact supb1 h c hc
  · exact supb2 h c hc
  · exact supb3 h c hc
  · exact supb4 h c hc
  · exact supb5 h c hc
  · exact supb6 h c hc
  · exact supb7 h c hc
  · exact supb8 h c hc
  · exact supb9 h c hc
  · exact supb10 h c hc
  · exact supb11 h c hc
  · exact supb12 h c hc
  · exact supb13 h c hc
  · exact supb14 h c hc
  · exact supb15 h c hc
  · exact supb16 h c hc
  · exact supb17 h c hc
  · exact supb18 h c hc
  · exact supb19 h c hc
  · exact supb20 h c hc
  · exact supb21 h c hc
  · exact supb22 h c hc
  · exact supb23 h c hc
  · exact supb24 h c hc
  · exact supb25 h c hc
  · exact absurd hc (h27 c)
/-- sums over the grid -/
def SN (m u : Fin 13 → Fin 48 → ℝ) (UL UR : Fin 13 → ℝ) (t : ℝ) (c : Fin 13) (k : Fin 3) : ℝ := ∑ ν ∈ range 14251, ker (yN ν) (Mu m u (yN ν)) t*fnc m u Mr UL UR (yN ν) c k
def SE (m u : Fin 13 → Fin 48 → ℝ) (UL UR : Fin 13 → ℝ) (t : ℝ) (c : Fin 13) (k : Fin 3) : ℝ := ∑ ν ∈ range 14251, edg (yN ν) (Mu m u (yN ν)) t*fnc m u Mr UL UR (yN ν) c k
def SS (m u : Fin 13 → Fin 48 → ℝ) (t : ℝ) : ℝ := ∑ ν ∈ range 14251, slo (yN ν) (Mu m u (yN ν)) t
theorem near_chk : ∀ i c : Fin 13, ∀ b < 28, (if nr (13*b+i) = 1 ∧ nr (13*b+c) = 1 then 1 else 0) =
    ∑ e : Fin 2, ∑ p : Fin 2, if cel (2*i+e) p = c then (if b ∈ Bk (2*i+e) then 1 else 0) else 0 := by decide +kernel
theorem near_chk1 : ∀ i : Fin 13, ∀ b < 28, (if nr (13*b+i) = 1 then 1 else 0) = ∑ e : Fin 2, if b ∈ Bk (2*i+e) then 1 else 0 := by decide +kernel
theorem Bk_sub : ∀ i : Fin 13, ∀ e : Fin 2, Bk (2*i+e) ⊆ range 28 := by decide +kernel
theorem bk_sum (i : Fin 13) (e : Fin 2) (a : ℕ → ℝ) : ∑ b ∈ Bk (2*i+e), a b = ∑ b ∈ range 28, ((if b ∈ Bk (2*i+e) then 1 else 0:ℕ):ℝ)*a b := by
  rw [← sum_subset (Bk_sub i e) (f:=fun b => ((if b ∈ Bk (2*i+e) then 1 else 0:ℕ):ℝ)*a b) (fun b _ hb => by beta_reduce; rw [if_neg hb]; simp)]
  exact sum_congr rfl fun b hb => by rw [if_pos hb]; simp
theorem near_split (i c : Fin 13) (a : ℕ → ℝ) : ∑ b ∈ range 28 with (nr (13*b+i) = 1 ∧ nr (13*b+c) = 1), a b =
    ∑ e : Fin 2, ∑ p : Fin 2, if cel (2*i+e) p = c then ∑ b ∈ Bk (2*i+e), a b else 0 := by
  have h₁ (e p : Fin 2) : (if cel (2*i+e) p = c then ∑ b ∈ Bk (2*i+e), a b else 0) =
      ∑ b ∈ range 28, ((if cel (2*i+e) p = c then (if b ∈ Bk (2*i+e) then 1 else 0) else 0:ℕ):ℝ)*a b := by
    split
    · exact bk_sum i e a
    · simp
  simp only [h₁]
  rw [sum_filter]
  simp only [Fin.sum_univ_two,← sum_add_distrib,← add_mul]
  refine sum_congr rfl fun b hb => ?_
  have := near_chk i c b (mem_range.mp hb)
  simp only [Fin.sum_univ_two] at this
  have e₁ : (if nr (13*b+i) = 1 ∧ nr (13*b+c) = 1 then a b else 0) = ((if nr (13*b+i) = 1 ∧ nr (13*b+c) = 1 then 1 else 0:ℕ):ℝ)*a b := by split <;> simp
  rw [e₁,this]; push_cast; ring
theorem near_split1 (i : Fin 13) (a : ℕ → ℝ) : ∑ b ∈ range 28 with nr (13*b+i) = 1, a b = ∑ e : Fin 2, ∑ b ∈ Bk (2*i+e), a b := by
  simp only [bk_sum]
  rw [sum_filter]
  simp only [Fin.sum_univ_two,← sum_add_distrib,← add_mul]
  refine sum_congr rfl fun b hb => ?_
  have := near_chk1 i b (mem_range.mp hb)
  simp only [Fin.sum_univ_two] at this
  have e₁ : (if nr (13*b+i) = 1 then a b else 0) = ((if nr (13*b+i) = 1 then 1 else 0:ℕ):ℝ)*a b := by split <;> simp
  rw [e₁,this]; push_cast; ring
/-- slot of a functional -/
def sl6 (p : Fin 2) (k : Fin 3) : Fin 6 := ⟨3*p+k,by omega⟩
theorem Fs_at (i : Fin 13) (e p : Fin 2) (c : Fin 13) (k : Fin 3) (hc : cel (2*i+e) p = c) (ν : ℕ) : Fs m u UL UR (2*i+e) ν (sl6 p k) = fnc m u Mr UL UR (yN ν) c k := by
  have h₁ : fc m u UL UR (cel (2*i+e) p) ν k = fnc m u Mr UL UR (yN ν) c k := by
    unfold fc; rw [dif_pos (by rw [hc]; exact c.2)]; congr 1; exact Fin.ext hc
  rw [← h₁]; unfold Fs f2 sl6
  fin_cases p <;> fin_cases k <;> rfl
/-- kernel values of a side -/
def NN (m u : Fin 13 → Fin 48 → ℝ) (UL UR : Fin 13 → ℝ) (i : Fin 13) (t : ℝ) (e p : Fin 2) (k : Fin 3) : ℝ := ∑ b ∈ Bk (2*i+e), bN m u b (Fs m u UL UR (2*i+e)) t (sl6 p k)
def NE (m u : Fin 13 → Fin 48 → ℝ) (UL UR : Fin 13 → ℝ) (i : Fin 13) (t : ℝ) (e p : Fin 2) (k : Fin 3) : ℝ := ∑ b ∈ Bk (2*i+e), bE m u b (Fs m u UL UR (2*i+e)) t (sl6 p k)
theorem split_N (h : Mot m u UL UR) (i c : Fin 13) (k : Fin 3) {t : ℝ} (ht : |t-Cr i| ≤ 0.1375) :
    |SN m u UL UR t c k-∑ e : Fin 2, ∑ p : Fin 2, if cel (2*i+e) p = c then NN m u UL UR i t e p k else 0| ≤ (FTt (39*i+(3*c+k)):ℝ)/2^100 := by
  unfold SN
  rw [grid_sum,← sum_filter_add_sum_filter_not (range 28) (fun b => nr (13*b+i) = 1 ∧ nr (13*b+c) = 1),near_split i c]
  have e₁ (e p : Fin 2) : (if cel (2*i+e) p = c then ∑ b ∈ Bk (2*i+e), ∑ ν ∈ Ib b, ker (yN ν) (Mu m u (yN ν)) t*fnc m u Mr UL UR (yN ν) c k else 0) =
      if cel (2*i+e) p = c then NN m u UL UR i t e p k else 0 := by
    split
    · rename_i hc; unfold NN bN
      exact sum_congr rfl fun b _ => sum_congr rfl fun ν _ => by rw [Fs_at i e p c k hc]
    · rfl
  simp only [e₁]
  rw [add_sub_cancel_left]
  exact far_sum h.env (sup_all h) i c k (fun b hb ν hν => (ks_ok h.env hb i hν ht).1)
theorem split_E (h : Mot m u UL UR) (i c : Fin 13) (k : Fin 3) {t : ℝ} (ht : |t-Cr i| ≤ 0.1375) :
    |SE m u UL UR t c k-∑ e : Fin 2, ∑ p : Fin 2, if cel (2*i+e) p = c then NE m u UL UR i t e p k else 0| ≤ (FTt (39*i+(3*c+k)):ℝ)/2^100 := by
  unfold SE
  rw [grid_sum,← sum_filter_add_sum_filter_not (range 28) (fun b => nr (13*b+i) = 1 ∧ nr (13*b+c) = 1),near_split i c]
  have e₁ (e p : Fin 2) : (if cel (2*i+e) p = c then ∑ b ∈ Bk (2*i+e), ∑ ν ∈ Ib b, edg (yN ν) (Mu m u (yN ν)) t*fnc m u Mr UL UR (yN ν) c k else 0) =
      if cel (2*i+e) p = c then NE m u UL UR i t e p k else 0 := by
    split
    · rename_i hc; unfold NE bE
      exact sum_congr rfl fun b _ => sum_congr rfl fun ν _ => by rw [Fs_at i e p c k hc]
    · rfl
  simp only [e₁]
  rw [add_sub_cancel_left]
  exact far_sum h.env (sup_all h) i c k (fun b hb ν hν => (ks_ok h.env hb i hν ht).2)
theorem split_S (h : Mot m u UL UR) (i : Fin 13) {t : ℝ} (ht : |t-Cr i| ≤ 0.1375) :
    |SS m u t-∑ e : Fin 2, ∑ b ∈ Bk (2*i+e), bS m u b t| ≤ (SFt i:ℝ)/2^100 := by
  unfold SS
  rw [grid_sum,← sum_filter_add_sum_filter_not (range 28) (fun b => nr (13*b+i) = 1),near_split1 i]
  unfold bS
  rw [add_sub_cancel_left]
  exact slo_sum h.env i ht
end Wits.Gaussian.V14.Red.EP

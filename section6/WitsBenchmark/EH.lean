/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EGd
public import WitsBenchmark.EI

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
/-! Endpoint matrix, part 18: the grid is cut into 28 blocks; near and far parts of all sums. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
def ksN (b i : Nat) : Nat := Nat.add (Nat.mul (nr (Nat.add (Nat.mul 13 b) i)) (Nat.mul 91 (Nat.pow 2 100))) (Nat.mul (Nat.sub 1 (nr (Nat.add (Nat.mul 13 b) i))) (KT (Nat.add (Nat.mul 13 b) i)))
def dmN (b c : Nat) : Nat := mxN (adN (st b) (Pn c)) (adN (Nat.sub (st (Nat.add b 1)) 1) (Pn c))
/-- slot of a near cell -/
def slt (b c : Nat) : Nat := Nat.sub 1 (Nat.sub 1 (adN c (qa b)))
def fmN (b c k : Nat) : Nat := FMt (Nat.add (Nat.mul 6 b) (Nat.add (Nat.mul 3 (slt b c)) k))
def feN (b c k : Nat) : Nat := bnd (eT (Nat.add (Nat.mul 13 b) c)) fun e => Nat.rec (motive := fun _ => Nat)
  (Nat.add (Nat.div (Nat.mul e (Nat.add 2000 (Nat.mul 90 (Nat.add (Nat.mul 16 (dmN b c)) 275)))) 2000) 1) (fun _ _ => Nat.mul 90 e) k
def fsN (b c k : Nat) : Nat := Nat.add (Nat.mul (nr (Nat.add (Nat.mul 13 b) c)) (Nat.mul (fmN b c k) (Nat.pow 2 60))) (Nat.mul (Nat.sub 1 (nr (Nat.add (Nat.mul 13 b) c))) (feN b c k))
def ndN (b : Nat) : Nat := Nat.sub (st (Nat.add b 1)) (st b)
def FTc (i c k : Nat) : Nat := runN (fun b => Nat.mul (Nat.sub 1 (Nat.mul (nr (Nat.add (Nat.mul 13 b) i)) (nr (Nat.add (Nat.mul 13 b) c))))
  (Nat.mul (ndN b) (Nat.add (Nat.div (Nat.mul (ksN b i) (fsN b c k)) (Nat.pow 2 100)) 1))) 28
def SFc (i : Nat) : Nat := runN (fun b => Nat.mul (Nat.sub 1 (nr (Nat.add (Nat.mul 13 b) i))) (Nat.mul (Nat.mul (ndN b) 90) (KT (Nat.add (Nat.mul 13 b) i)))) 28
def chkF (i : Nat) : Nat := runN (fun c => runN (fun k => Nat.sub (FTc i c k) (FTt (Nat.add (Nat.mul 39 i) (Nat.add (Nat.mul 3 c) k)))) 3) 13
def chkB (b : Nat) : Nat := runN (fun c => Nat.mul (Nat.sub 1 (nr (Nat.add (Nat.mul 13 b) c)))
  (chkE (st b) (Nat.sub (st (Nat.add b 1)) 1) (Pn c) (Pn (qa b)) (Pn (qb b)) (Mn c) (Mn (qa b)) (Mn (qb b)) (eT (Nat.add (Nat.mul 13 b) c)) (KT (Nat.add (Nat.mul 13 b) c)))) 13
theorem chkB0 : runN chkB 9 = 0 := by decide +kernel
theorem chkB1 : runN (fun b => chkB (Nat.add 9 b)) 10 = 0 := by decide +kernel
theorem chkB2 : runN (fun b => chkB (Nat.add 19 b)) 9 = 0 := by decide +kernel
theorem chkF0 : runN chkF 4 = 0 := by decide +kernel
theorem chkF1 : runN (fun i => chkF (Nat.add 4 i)) 5 = 0 := by decide +kernel
theorem chkF2 : runN (fun i => chkF (Nat.add 9 i)) 4 = 0 := by decide +kernel
theorem chkS : runN (fun i => Nat.sub (SFc i) (SFt i)) 13 = 0 := by decide +kernel
theorem chkB_all (b : ℕ) (hb : b < 28) : chkB b = 0 := by
  rcases lt_or_ge b 9 with h|h
  · exact runN_zero chkB0 b h
  rcases lt_or_ge b 19 with h'|h'
  · have := runN_zero chkB1 (b-9) (by omega); rwa [show Nat.add 9 (b-9) = b by simp only [Nat.add_eq]; omega] at this
  · have := runN_zero chkB2 (b-19) (by omega); rwa [show Nat.add 19 (b-19) = b by simp only [Nat.add_eq]; omega] at this
theorem chkF_all (i : ℕ) (hi : i < 13) : chkF i = 0 := by
  rcases lt_or_ge i 4 with h|h
  · exact runN_zero chkF0 i h
  rcases lt_or_ge i 9 with h'|h'
  · have := runN_zero chkF1 (i-4) (by omega); rwa [show Nat.add 4 (i-4) = i by simp only [Nat.add_eq]; omega] at this
  · have := runN_zero chkF2 (i-9) (by omega); rwa [show Nat.add 9 (i-9) = i by simp only [Nat.add_eq]; omega] at this
theorem geo_ok : st 0 = 0 ∧ st 28 = 14251 ∧ ∀ b < 28, st b < st (b+1) ∧ qa b < 13 ∧ qb b < 13 := by decide +kernel
theorem nr_ok : ∀ b < 28, ∀ c < 13, (nr (13*b+c) = 1 ∧ (c = qa b ∨ c = qb b) ∧ 1 ≤ b ∧ b ≤ 26) ∨ nr (13*b+c) = 0 := by decide +kernel
/-- the nodes of a block -/
def Ib (b : ℕ) : Finset ℕ := Ico (st b) (st (b+1))
theorem grid_sum (f : ℕ → ℝ) : ∑ ν ∈ range 14251, f ν = ∑ b ∈ range 28, ∑ ν ∈ Ib b, f ν := by
  have h : ∀ B ≤ 28, st 0 ≤ st B ∧ ∑ b ∈ range B, ∑ ν ∈ Ib b, f ν = ∑ ν ∈ Ico (st 0) (st B), f ν := by
    intro B
    induction B with
    | zero => intro _; simp
    | succ B ih =>
      intro hB
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      have h₃ := (geo_ok.2.2 B (by omega)).1.le
      exact ⟨h₁.trans h₃,by rw [sum_range_succ,h₂]; exact sum_Ico_consecutive _ h₁ h₃⟩
  rw [(h 28 le_rfl).2,geo_ok.1,geo_ok.2.1,range_eq_Ico]
noncomputable section
/-- all that is known about the true quantities -/
structure Env (m u μ d : Fin 13 → Fin 48 → ℝ) (C M σ UL UR : Fin 13 → ℝ) : Prop where
  src : Src m u μ d C M σ
  sμ : ∀ c, |∑ j, μ c j-1| ≤ 1/10^6
  hC : ∀ c : Fin 13, C c = yN (Pn c)
  hM : ∀ c : Fin 13, M c = (Mn c:ℝ)/2^160
  hL : ∀ c, |UL c-C c| ≤ 0.1375
  hR : ∀ c, |UR c-C c| ≤ 0.1375
/-- the suprema of the near functionals -/
def Sup (m u : Fin 13 → Fin 48 → ℝ) (M UL UR : Fin 13 → ℝ) : Prop :=
  ∀ b < 28, ∀ c : Fin 13, nr (13*b+c) = 1 → ∀ ν ∈ Ib b, ∀ k : Fin 3, |fnc m u M UL UR (yN ν) c k| *S ≤ fmN b c k
variable {m u μ d : Fin 13 → Fin 48 → ℝ} {C M σ UL UR : Fin 13 → ℝ}
theorem Ib_mem {b ν : ℕ} (h : ν ∈ Ib b) : st b ≤ ν ∧ ν ≤ st (b+1)-1 := by
  have := mem_Ico.mp h; omega
theorem far_cell (h : Env m u μ d C M σ UL UR) {b : ℕ} (hb : b < 28) (c : Fin 13) (hc : nr (13*b+c) = 0) {ν : ℕ} (hν : ν ∈ Ib b) :
    (Sh m u (yN ν) c ≤ (eT (13*b+c):ℝ)/2^100 ∧ ∀ x, |x-C c| ≤ 0.1375 → M c*gg (yN ν-x)/Dt m u (yN ν) ≤ (eT (13*b+c):ℝ)/2^100) ∧
    (∀ t, |t-C c| ≤ 0.1375 → |ker (yN ν) (Mu m u (yN ν)) t| ≤ (KT (13*b+c):ℝ)/2^100 ∧ |edg (yN ν) (Mu m u (yN ν)) t| ≤ (KT (13*b+c):ℝ)/2^100 ∧
      |slo (yN ν) (Mu m u (yN ν)) t| ≤ 90*((KT (13*b+c):ℝ)/2^100)) ∧ 2.275 ≤ 2*|yN ν-C c| := by
  have h₁ := runN_zero (chkB_all b hb) c c.2
  have hc' : nr (Nat.add (Nat.mul 13 b) c) = 0 := hc
  rw [hc'] at h₁
  simp only [Nat.sub_eq,Nat.mul_eq,Nat.sub_zero,one_mul] at h₁
  obtain ⟨-,h₂,h₃⟩ := geo_ok.2.2 b hb
  exact chkE_ok (q:=⟨qa b,h₂⟩) (q':=⟨qb b,h₃⟩) h.src h.sμ (h.hC c) (h.hC _) (h.hC _) (h.hM c) (h.hM _) (h.hM _) h₁ (Ib_mem hν).1 (Ib_mem hν).2
theorem ks_ok (h : Env m u μ d C M σ UL UR) {b : ℕ} (hb : b < 28) (i : Fin 13) {ν : ℕ} (hν : ν ∈ Ib b) {t : ℝ} (ht : |t-C i| ≤ 0.1375) :
    |ker (yN ν) (Mu m u (yN ν)) t| ≤ (ksN b i:ℝ)/2^100 ∧ |edg (yN ν) (Mu m u (yN ν)) t| ≤ (ksN b i:ℝ)/2^100 := by
  unfold ksN
  rcases nr_ok b hb i i.2 with h₁|h₁
  · have hc' : nr (Nat.add (Nat.mul 13 b) i) = 1 := h₁.1
    rw [hc']
    have := ker_near (y:=yN ν) (to_mu (y:=yN ν) h.src ht)
    simp only [Nat.sub_eq,Nat.mul_eq,Nat.add_eq,Nat.pow_eq,Nat.sub_self,zero_mul,one_mul,add_zero]
    rw [show (((91*2^100:ℕ):ℕ):ℝ)/2^100 = 91 by norm_num]; exact this
  · have hc' : nr (Nat.add (Nat.mul 13 b) i) = 0 := h₁
    rw [hc']
    simp only [Nat.sub_eq,Nat.mul_eq,Nat.add_eq,Nat.sub_zero,zero_mul,one_mul,zero_add]
    have := (far_cell h hb i h₁ hν).2.1 t ht
    exact ⟨this.1,this.2.1⟩
theorem fs_ok (h : Env m u μ d C M σ UL UR) (hs : Sup m u M UL UR) {b : ℕ} (hb : b < 28) (c : Fin 13) {ν : ℕ} (hν : ν ∈ Ib b) (k : Fin 3) :
    |fnc m u M UL UR (yN ν) c k| ≤ (fsN b c k:ℝ)/2^100 := by
  unfold fsN
  rcases nr_ok b hb c c.2 with h₁|h₁
  · have hc' : nr (Nat.add (Nat.mul 13 b) c) = 1 := h₁.1
    rw [hc']
    have := hs b hb c h₁.1 ν hν k
    simp only [Nat.sub_eq,Nat.mul_eq,Nat.add_eq,Nat.pow_eq,Nat.sub_self,zero_mul,one_mul,add_zero]
    push_cast; rw [le_div_iff₀ (by positivity)]
    have hS : (S:ℝ) = 2^40 := by norm_num [S]
    rw [hS] at this
    calc _ = |fnc m u M UL UR (yN ν) c k| *2^40*2^60 := by ring
      _ ≤ (fmN b c k:ℝ)*2^60 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by norm_num
  · have hc' : nr (Nat.add (Nat.mul 13 b) c) = 0 := h₁
    rw [hc']
    simp only [Nat.sub_eq,Nat.mul_eq,Nat.add_eq,Nat.sub_zero,zero_mul,one_mul,zero_add]
    have hf := (far_cell h hb c h₁ hν).1
    have hr : |yN ν-C c|+0.1375 ≤ (16*(dmN b c:ℝ)+275)/2000 := by
      rw [h.hC c,yN_dist]
      unfold dmN; rw [mxN_eq]; push_cast; rw [adN_real,adN_real]
      have a₁ : ((st b:ℕ):ℝ) ≤ ν := by exact_mod_cast (Ib_mem hν).1
      have a₂ : (ν:ℝ) ≤ ((Nat.sub (st (Nat.add b 1)) 1:ℕ):ℝ) := by exact_mod_cast (Ib_mem hν).2
      have : |(ν:ℝ)-(Pn c:ℕ)| ≤ max |((st b:ℕ):ℝ)-(Pn c:ℕ)| |((Nat.sub (st (Nat.add b 1)) 1:ℕ):ℝ)-(Pn c:ℕ)| := abs_le_max_abs_abs (by linarith) (by linarith)
      linarith
    have := fnc_far (y:=yN ν) h.src (h.hL c) (h.hR c) hr hf
    unfold feN; rw [bnd_eq]
    have he : eT (Nat.add (Nat.mul 13 b) c) = eT (13*b+c) := rfl
    rw [he]
    fin_cases k
    · refine this.1.trans ?_
      have hu := div_up (Nat.mul (eT (13*b+c)) (Nat.add 2000 (Nat.mul 90 (Nat.add (Nat.mul 16 (dmN b c)) 275)))) 2000 (by norm_num)
      rw [le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) hu
      push_cast [Nat.mul_eq,Nat.add_eq]; ring
    · refine this.2.1.trans (le_of_eq ?_)
      change _ = ((90*eT (13*b+c):ℕ):ℝ)/2^100; push_cast; ring
    · refine this.2.2.trans (le_of_eq ?_)
      change _ = ((90*eT (13*b+c):ℕ):ℝ)/2^100; push_cast; ring
/-- the sum over all blocks where one of the two cells is far -/
theorem far_sum (h : Env m u μ d C M σ UL UR) (hs : Sup m u M UL UR) (i c : Fin 13) (k : Fin 3) {kk : ℕ → ℝ} (hk : ∀ b < 28, ∀ ν ∈ Ib b, |kk ν| ≤ (ksN b i:ℝ)/2^100) :
    |∑ b ∈ range 28 with ¬(nr (13*b+i) = 1 ∧ nr (13*b+c) = 1), ∑ ν ∈ Ib b, kk ν*fnc m u M UL UR (yN ν) c k| ≤ (FTt (39*i+(3*c+k)):ℝ)/2^100 := by
  have hc : FTc i c k ≤ FTt (39*i+(3*c+k)) := Nat.sub_eq_zero_iff_le.mp (runN_zero (runN_zero (chkF_all i i.2) c c.2) k k.2)
  have hc' : (FTc i c k:ℝ) ≤ (FTt (39*i+(3*c+k)):ℝ) := by exact_mod_cast hc
  refine le_trans ?_ (div_le_div_of_nonneg_right hc' (by positivity))
  unfold FTc; rw [runN_sum]; push_cast
  rw [sum_div,sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb => ?_)
  have hb := mem_range.mp hb
  split
  · rename_i hn
    have hz : nr (13*b+i)*nr (13*b+c) = 0 := by
      rcases nr_ok b hb i i.2 with h₁|h₁
      · rcases nr_ok b hb c c.2 with h₂|h₂
        · exact absurd ⟨h₁.1,h₂.1⟩ hn
        · rw [h₂,mul_zero]
      · rw [h₁,zero_mul]
    have hz' : Nat.sub 1 (Nat.mul (nr (Nat.add (Nat.mul 13 b) i)) (nr (Nat.add (Nat.mul 13 b) c))) = 1 := by
      have : Nat.mul (nr (Nat.add (Nat.mul 13 b) i)) (nr (Nat.add (Nat.mul 13 b) c)) = 0 := hz
      rw [this]
    rw [hz']
    have hcard : ((Ib b).card:ℝ) = (ndN b:ℝ) := by unfold Ib ndN; rw [Nat.card_Ico]; rfl
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hp (ν) (hν : ν ∈ Ib b) : |kk ν*fnc m u M UL UR (yN ν) c k| ≤ ((Nat.add (Nat.div (Nat.mul (ksN b i) (fsN b c k)) (Nat.pow 2 100)) 1:ℕ):ℝ)/2^100 := by
      rw [abs_mul,le_div_iff₀ (by positivity)]
      refine le_trans ?_ (div_up (Nat.mul (ksN b i) (fsN b c k)) (Nat.pow 2 100) (by norm_num))
      calc _ ≤ (ksN b i:ℝ)/2^100*((fsN b c k:ℝ)/2^100)*2^100 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul (hk b hb ν hν) (fs_ok h hs hb c hν k) (abs_nonneg _) (by positivity)) (by positivity)
        _ = _ := by push_cast [Nat.mul_eq,Nat.pow_eq]; field_simp; (try ring)
    refine (sum_le_sum hp).trans (le_of_eq ?_)
    rw [sum_const,nsmul_eq_mul,hcard]
    push_cast [Nat.mul_eq,Nat.add_eq]; ring
  · rw [abs_zero]; positivity
theorem slo_sum (h : Env m u μ d C M σ UL UR) (i : Fin 13) {t : ℝ} (ht : |t-C i| ≤ 0.1375) :
    |∑ b ∈ range 28 with ¬(nr (13*b+i) = 1), ∑ ν ∈ Ib b, slo (yN ν) (Mu m u (yN ν)) t| ≤ (SFt i:ℝ)/2^100 := by
  have hc : SFc i ≤ SFt i := Nat.sub_eq_zero_iff_le.mp (runN_zero chkS i i.2)
  have hc' : (SFc i:ℝ) ≤ (SFt i:ℝ) := by exact_mod_cast hc
  refine le_trans ?_ (div_le_div_of_nonneg_right hc' (by positivity))
  unfold SFc; rw [runN_sum]; push_cast
  rw [sum_div,sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb => ?_)
  have hb := mem_range.mp hb
  split
  · rename_i hn
    have hz : nr (13*b+i) = 0 := by
      rcases nr_ok b hb i i.2 with h₁|h₁
      · exact absurd h₁.1 hn
      · exact h₁
    have hz' : nr (Nat.add (Nat.mul 13 b) i) = 0 := hz
    rw [hz']
    have hcard : ((Ib b).card:ℝ) = (ndN b:ℝ) := by unfold Ib ndN; rw [Nat.card_Ico]; rfl
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun ν hν => ((far_cell h hb i hz hν).2.1 t ht).2.2).trans (le_of_eq ?_)
    rw [sum_const,nsmul_eq_mul,hcard]
    have he : KT (Nat.add (Nat.mul 13 b) i) = KT (13*b+i) := rfl
    rw [he]
    simp only [Nat.sub_eq,Nat.mul_eq,Nat.sub_zero,one_mul]; push_cast; ring
  · rw [abs_zero]; positivity
end
end Wits.Gaussian.V14.Red.EP

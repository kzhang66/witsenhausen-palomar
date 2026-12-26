/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EL

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
/-! Endpoint matrix, part 22: the evaluated blocks, attached to the grid. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
/-- numeric conditions of a block between l and r -/
def chkW (b l r n₀ g MR G Gn eF : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (adN (st b) (Nat.add (Pn l) n₀)) (adN (Pn r) (Nat.add (Pn l) g))) (Nat.sub g 1100))
   (Nat.add (Nat.add (nearN ⟨Nat.mul (Nat.mul (Mn r) S) 1048576,0⟩ ⟨Nat.mul (Nat.mul MR (Mn l)) 1048576,0⟩ (Nat.mul MR (Mn l))) (nearN ⟨Nat.mul g S,0⟩ ⟨Nat.mul G 125,Nat.mul Gn 125⟩ 125))
    (Nat.add (Nat.sub (runN (fun c => Nat.mul (Nat.sub 1 (nr (Nat.add (Nat.mul 13 b) c))) (eT (Nat.add (Nat.mul 13 b) c))) 13) (Nat.mul eF 1152921504606846976)) (Nat.sub (st (Nat.add b 1)) (Nat.add (st b) (Nat.sub (Nat.add g 1) n₀)))))
noncomputable section
variable {m u : Fin 13 → Fin 48 → ℝ} {UL UR : Fin 13 → ℝ}
abbrev EnvR (m u : Fin 13 → Fin 48 → ℝ) (UL UR : Fin 13 → ℝ) : Prop := Env m u μr dr Cr Mr σr UL UR
/-- sums over the nodes of a block -/
def bN (m u : Fin 13 → Fin 48 → ℝ) (b : ℕ) (g : ℕ → Fin 6 → ℝ) (t : ℝ) (i : Fin 6) : ℝ := ∑ ν ∈ Ib b, ker (yN ν) (Mu m u (yN ν)) t*g ν i
def bE (m u : Fin 13 → Fin 48 → ℝ) (b : ℕ) (g : ℕ → Fin 6 → ℝ) (t : ℝ) (i : Fin 6) : ℝ := ∑ ν ∈ Ib b, edg (yN ν) (Mu m u (yN ν)) t*g ν i
def bS (m u : Fin 13 → Fin 48 → ℝ) (b : ℕ) (t : ℝ) : ℝ := ∑ ν ∈ Ib b, slo (yN ν) (Mu m u (yN ν)) t
theorem Ib_sum (b : ℕ) (f : ℕ → ℝ) : ∑ ν ∈ Ib b, f ν = ∑ n ∈ range (ndN b), f (st b+n) := by unfold Ib; rw [sum_Ico_eq_sum_range]; rfl
/-- the far shares of a block -/
theorem rest_le (h : EnvR m u UL UR) {b eF : ℕ} (hb : b < 28) (T : Finset (Fin 13)) (hT : ∀ c, c ∉ T → nr (13*b+c) = 0) {ν : ℕ} (hν : ν ∈ Ib b)
    (he : Nat.sub (runN (fun c => Nat.mul (Nat.sub 1 (nr (Nat.add (Nat.mul 13 b) c))) (eT (Nat.add (Nat.mul 13 b) c))) 13) (Nat.mul eF 1152921504606846976) = 0) :
    Rest m u (yN ν) T*S ≤ eF := by
  have h₁ : (runN (fun c => Nat.mul (Nat.sub 1 (nr (Nat.add (Nat.mul 13 b) c))) (eT (Nat.add (Nat.mul 13 b) c))) 13:ℕ) ≤ eF*1152921504606846976 := Nat.sub_eq_zero_iff_le.mp he
  have h₁ : ((runN (fun c => Nat.mul (Nat.sub 1 (nr (Nat.add (Nat.mul 13 b) c))) (eT (Nat.add (Nat.mul 13 b) c))) 13:ℕ):ℝ) ≤ (eF:ℝ)*1152921504606846976 := by exact_mod_cast h₁
  rw [runN_sum,Nat.cast_sum,sum_range] at h₁
  have h₂ : Rest m u (yN ν) T ≤ ∑ c : Fin 13, ((Nat.mul (Nat.sub 1 (nr (Nat.add (Nat.mul 13 b) c))) (eT (Nat.add (Nat.mul 13 b) c)):ℕ):ℝ)/2^100 := by
    unfold Rest
    refine (sum_le_sum (g:=fun c : Fin 13 => ((Nat.mul (Nat.sub 1 (nr (Nat.add (Nat.mul 13 b) c))) (eT (Nat.add (Nat.mul 13 b) c)):ℕ):ℝ)/2^100) fun c hc => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ => by positivity)
    have hn := hT c (mem_sdiff.mp hc).2
    have hn' : nr (Nat.add (Nat.mul 13 b) c) = 0 := hn
    have := (far_cell h hb c hn hν).1.1
    beta_reduce; rw [hn']; simp only [Nat.sub_eq,Nat.sub_zero,Nat.mul_eq,one_mul]; exact this
  rw [← sum_div,le_div_iff₀ (by positivity)] at h₂
  have hS : (S:ℝ) = 1099511627776 := by norm_num [S]
  rw [hS]
  have := h₂.trans h₁
  norm_num at this ⊢
  linarith
theorem block_grid (h : EnvR m u UL UR) (hL : ∀ c, |UL c-Cr c-eLr c| ≤ σr c) (hR : ∀ c, |UR c-Cr c-eRr c| ≤ σr c)
    {w : WD} {l r : Fin 13} {b n₀ g K : ℕ} (hb : b < 28) (hne : l ≠ r) (hdl : CDok μr dr (σr l) (eLr l) (eRr l) w.l l 1) (hdr : CDok μr dr (σr r) (eLr r) (eRr r) w.r r (-1))
    (hT : ∀ c, c ∉ ({l,r}:Finset (Fin 13)) → nr (13*b+c) = 0) (hG : w.G.r = 1)
    (hw : chkW b l r n₀ g w.MR w.G.p w.G.n w.eF = 0) (hN : ndN b ≤ 1101)
    (hK : runN (fun i => nd PT w (Nat.add n₀ i) (Nat.sub (g-n₀) i)) (ndN b) = K) (hlt : K < X^432) :
    DigOK (Cr l) (σr l) (eLr l) (eRr l) 1 0 (bN m u b fun ν => f2 (fnc m u Mr UL UR (yN ν) l) (fnc m u Mr UL UR (yN ν) r))
      (bE m u b fun ν => f2 (fnc m u Mr UL UR (yN ν) l) (fnc m u Mr UL UR (yN ν) r)) (bS m u b) (fun j => (dig K j:ℝ)) ∧
    DigOK (Cr r) (σr r) (eLr r) (eRr r) (-1) 1 (bN m u b fun ν => f2 (fnc m u Mr UL UR (yN ν) l) (fnc m u Mr UL UR (yN ν) r))
      (bE m u b fun ν => f2 (fnc m u Mr UL UR (yN ν) l) (fnc m u Mr UL UR (yN ν) r)) (bS m u b) (fun j => (dig K j:ℝ)) ∧
    ∀ ν ∈ Ib b, ∀ i, |f2 (fnc m u Mr UL UR (yN ν) l) (fnc m u Mr UL UR (yN ν) r) i| *S ≤ w.FM.getD i 0 := by
  unfold chkW at hw; simp only [Nat.add_eq,Nat.add_eq_zero] at hw
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,⟨h₄,h₅⟩,h₆,h₇⟩ := hw
  have e₁ := adN_zero h₁
  have e₂ := adN_zero h₂
  have h₃ : g ≤ 1100 := Nat.sub_eq_zero_iff_le.mp h₃
  have hst := (geo_ok.2.2 b hb).1
  have hnd : ndN b = st (b+1)-st b := rfl
  have h₇ : st (b+1) ≤ st b+(g+1-n₀) := Nat.sub_eq_zero_iff_le.mp h₇
  have h₀ : n₀+ndN b ≤ g+1 := by omega
  have hS := S_pos
  have hMl := h.src.M0 l
  have hMl' : (0:ℝ) < Mn l := by unfold Mr at hMl; by_contra hc; rw [not_lt] at hc; exact absurd hMl (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg hc (by positivity)))
  have hpair : PairOK μr dr Cr Mr σr eLr eRr w l r 1 (-1) := by
    refine ⟨hne,hdl,hdr,?_,?_⟩
    · have := nearN_ok h₄
      have v₁ : (⟨Nat.mul (Nat.mul (Mn r) S) 1048576,0⟩:P2).v = Mn r*S*1048576 := by unfold P2.v; push_cast [Nat.mul_eq]; ring
      have v₂ : (⟨Nat.mul (Nat.mul w.MR (Mn l)) 1048576,0⟩:P2).v = w.MR*Mn l*1048576 := by unfold P2.v; push_cast [Nat.mul_eq]; ring
      rw [v₁,v₂] at this; push_cast [Nat.mul_eq] at this
      unfold Mr
      have hp : (0:ℝ) < Mn l*1048576 := by positivity
      rw [show (Mn r:ℝ)/2^160/((Mn l:ℝ)/2^160)*S-w.MR = ((Mn r:ℝ)*S*1048576-w.MR*Mn l*1048576)/(Mn l*1048576) by field_simp; (try ring),abs_div,abs_of_pos hp,div_le_iff₀ hp]
      refine this.trans (le_of_eq ?_); norm_num; ring
    · have := nearN_ok h₅
      have v₁ : (⟨Nat.mul g S,0⟩:P2).v = g*S := by unfold P2.v; push_cast [Nat.mul_eq]; ring
      have v₂ : (⟨Nat.mul w.G.p 125,Nat.mul w.G.n 125⟩:P2).v = w.G.c*125 := by unfold P2.v B3.c; push_cast [Nat.mul_eq]; ring
      rw [v₁,v₂] at this
      unfold B3.Holds Cr yN; rw [hG]
      have e₂' : (Pn r:ℝ) = Pn l+g := by rw [e₂]; push_cast [Nat.add_eq]; ring
      rw [show (((Pn r:ℝ)-7125)/125-((Pn l:ℝ)-7125)/125)*S-w.G.c = (g*S-w.G.c*125)/125 by rw [e₂']; ring,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 125),div_le_iff₀ (by norm_num)]
      push_cast; rw [one_mul]; exact this
  have hy (n : ℕ) (hn : n < ndN b) : yN (st b+n) = Cr l+1*((n₀+n:ℕ)/125) ∧ yN (st b+n) = Cr r+(-1)*((g-n₀-n:ℕ)/125) := by
    have c₁ : (st b:ℝ) = Pn l+n₀ := by rw [e₁]; push_cast [Nat.add_eq]; ring
    have c₂ : (Pn r:ℝ) = Pn l+g := by rw [e₂]; push_cast [Nat.add_eq]; ring
    unfold Cr yN
    constructor
    · push_cast; rw [c₁]; ring
    · rw [show g-n₀-n = g-(n₀+n) by omega,Nat.cast_sub (by omega)]; push_cast; rw [c₁,c₂]; ring
  have hmem (n : ℕ) (hn : n < ndN b) : st b+n ∈ Ib b := by unfold Ib; rw [mem_Ico]; omega
  have hφ (n : ℕ) (hn : n < ndN b) : Rest m u (yN (st b+n)) {l,r}*S ≤ w.eF := rest_le h hb _ hT (hmem n hn) h₆
  have B := block_two (UL:=UL) (UR:=UR) h.src hpair hL hR PT_ok hN h₀ h₃ (fun n => yN (st b+n)) hy hφ hK hlt
  have B' := block_two_sup (UL:=UL) (UR:=UR) h.src hpair hL hR PT_ok hN h₀ h₃ (fun n => yN (st b+n)) hy hφ hK hlt
  refine ⟨B.1.fcongr (fun t i => ?_) (fun t i => ?_) (fun t => ?_),B.2.fcongr (fun t i => ?_) (fun t i => ?_) (fun t => ?_),fun ν hν i => ?_⟩
  all_goals first | (unfold sN bN; rw [Ib_sum]) | (unfold sE bE; rw [Ib_sum]) | (unfold sS bS; rw [Ib_sum]) | skip
  have := mem_Ico.mp hν
  have := B' (ν-st b) (by omega) i
  beta_reduce at this; rwa [show st b+(ν-st b) = ν by omega] at this
/-- a block outside the centres; `s = 1`: to the right, `s = -1`: to the left -/
theorem block_grid1 (h : EnvR m u UL UR) (hL : ∀ c, |UL c-Cr c-eLr c| ≤ σr c) (hR : ∀ c, |UR c-Cr c-eRr c| ≤ σr c)
    {w : WD} {l : Fin 13} {b n₀ K : ℕ} {s : ℝ} (hb : b < 28) (hdl : CDok μr dr (σr l) (eLr l) (eRr l) w.l l s)
    (hT : ∀ c, c ∉ ({l}:Finset (Fin 13)) → nr (13*b+c) = 0)
    (he : Nat.sub (runN (fun c => Nat.mul (Nat.sub 1 (nr (Nat.add (Nat.mul 13 b) c))) (eT (Nat.add (Nat.mul 13 b) c))) 13) (Nat.mul w.eF 1152921504606846976) = 0)
    (hN : ndN b ≤ 1101) (h₀ : n₀+ndN b ≤ 1101) (hy : (s = 1 ∧ st b = Pn l+n₀) ∨ (s = -1 ∧ st (b+1)+n₀ = Pn l+1))
    (hK : runN (fun i => nd1 PT w (Nat.add n₀ i)) (ndN b) = K) (hlt : K < X^432) :
    DigOK (Cr l) (σr l) (eLr l) (eRr l) s 0 (bN m u b fun ν => f2 (fnc m u Mr UL UR (yN ν) l) 0)
      (bE m u b fun ν => f2 (fnc m u Mr UL UR (yN ν) l) 0) (bS m u b) (fun j => (dig K j:ℝ)) ∧
    ∀ ν ∈ Ib b, ∀ i, |f2 (fnc m u Mr UL UR (yN ν) l) 0 i| *S ≤ w.FM.getD i 0 := by
  have hst := (geo_ok.2.2 b hb).1
  have hnd : ndN b = st (b+1)-st b := rfl
  rcases hy with ⟨rfl,hy⟩|⟨rfl,hy⟩
  · have hy' (n : ℕ) (hn : n < ndN b) : yN (st b+n) = Cr l+1*((n₀+n:ℕ)/125) := by unfold Cr yN; rw [hy]; push_cast; ring
    have hmem (n : ℕ) (hn : n < ndN b) : st b+n ∈ Ib b := by unfold Ib; rw [mem_Ico]; omega
    have B := block_one (UL:=UL) (UR:=UR) h.src hdl hL hR PT_ok hN h₀ (fun n => yN (st b+n)) hy' (fun n hn => rest_le h hb _ hT (hmem n hn) he) hK hlt
    refine ⟨B.1.fcongr (fun t i => ?_) (fun t i => ?_) (fun t => ?_),fun ν hν i => ?_⟩
    · unfold sN bN; rw [Ib_sum]
    · unfold sE bE; rw [Ib_sum]
    · unfold sS bS; rw [Ib_sum]
    · have := mem_Ico.mp hν
      have := B.2 (ν-st b) (by omega) i
      beta_reduce at this; rwa [show st b+(ν-st b) = ν by omega] at this
  · have hy' (n : ℕ) (hn : n < ndN b) : yN (st (b+1)-1-n) = Cr l+(-1)*((n₀+n:ℕ)/125) := by
      have : (st (b+1):ℝ)+n₀ = Pn l+1 := by exact_mod_cast hy
      unfold Cr yN; rw [show st (b+1)-1-n = st (b+1)-(1+n) by omega,Nat.cast_sub (by omega)]; push_cast; linarith
    have hmem (n : ℕ) (hn : n < ndN b) : st (b+1)-1-n ∈ Ib b := by unfold Ib; rw [mem_Ico]; omega
    have hre (f : ℕ → ℝ) : ∑ ν ∈ Ib b, f ν = ∑ n ∈ range (ndN b), f (st (b+1)-1-n) := by
      rw [Ib_sum,← sum_range_reflect]
      refine sum_congr rfl fun n hn => ?_
      have := mem_range.mp hn
      congr 1; omega
    have B := block_one (UL:=UL) (UR:=UR) h.src hdl hL hR PT_ok hN h₀ (fun n => yN (st (b+1)-1-n)) hy' (fun n hn => rest_le h hb _ hT (hmem n hn) he) hK hlt
    refine ⟨B.1.fcongr (fun t i => ?_) (fun t i => ?_) (fun t => ?_),fun ν hν i => ?_⟩
    · unfold sN bN; rw [hre]
    · unfold sE bE; rw [hre]
    · unfold sS bS; rw [hre]
    · have := mem_Ico.mp hν
      have := B.2 (st (b+1)-1-ν) (by omega) i
      beta_reduce at this; rwa [show st (b+1)-1-(st (b+1)-1-ν) = ν by omega] at this
end
end Wits.Gaussian.V14.Red.EP

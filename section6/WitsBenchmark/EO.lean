/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.ELd_M
public import WitsBenchmark.EM

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 200000
/-! Endpoint matrix, part 25: from blocks to sides. -/
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
variable {m u : Fin 13 → Fin 48 → ℝ} {UL UR : Fin 13 → ℝ}
def ndig (K : Nat) (j : Nat) : Nat := tk K 240 j
theorem ndig_eq (K j : ℕ) : ndig K j = dig K j := by unfold ndig tk dig; congr 1
/-- the two functions of a block between l and r -/
def two (m u : Fin 13 → Fin 48 → ℝ) (UL UR : Fin 13 → ℝ) (l r : Fin 13) (ν : ℕ) : Fin 6 → ℝ := f2 (fnc m u Mr UL UR (yN ν) l) (fnc m u Mr UL UR (yN ν) r)
def one (m u : Fin 13 → Fin 48 → ℝ) (UL UR : Fin 13 → ℝ) (l : Fin 13) (ν : ℕ) : Fin 6 → ℝ := f2 (fnc m u Mr UL UR (yN ν) l) 0
def SupB (m u : Fin 13 → Fin 48 → ℝ) (UL UR : Fin 13 → ℝ) (b : ℕ) : Prop := ∀ c : Fin 13, nr (13*b+c) = 1 → ∀ ν ∈ Ib b, ∀ k : Fin 3, |fnc m u Mr UL UR (yN ν) c k| *S ≤ fmN b c k
theorem sup_of {w : WD} {b : ℕ} {l r : Fin 13} (hc : ∀ c : Fin 13, nr (13*b+c) = 1 → (c = l ∧ slt b c = 0) ∨ (c = r ∧ slt b c = 1)) (hF : ∀ i : Fin 6, w.FM.getD i 0 = FMt (6*b+i))
    (h : ∀ ν ∈ Ib b, ∀ i, |two m u UL UR l r ν i| *S ≤ w.FM.getD i 0) : SupB m u UL UR b := by
  intro c hc' ν hν k
  have aux (s : ℕ) (i : Fin 6) (hi : (i:ℕ) = 3*s+k) (hs : slt b c = s) : fmN b c k = w.FM.getD i 0 := by
    rw [hF,hi]; unfold fmN; rw [hs]; rfl
  rcases hc c hc' with ⟨rfl,hs⟩|⟨rfl,hs⟩
  · rw [aux 0 ⟨k,by omega⟩ (by simp) hs]
    have := h ν hν ⟨k,by omega⟩
    fin_cases k <;> exact this
  · rw [aux 1 ⟨3+k,by omega⟩ (by simp) hs]
    have := h ν hν ⟨3+k,by omega⟩
    fin_cases k <;> exact this
theorem sup_of1 {w : WD} {b : ℕ} {l : Fin 13} (hc : ∀ c : Fin 13, nr (13*b+c) = 1 → (c = l ∧ slt b c = 0)) (hF : ∀ i : Fin 6, w.FM.getD i 0 = FMt (6*b+i))
    (h : ∀ ν ∈ Ib b, ∀ i, |one m u UL UR l ν i| *S ≤ w.FM.getD i 0) : SupB m u UL UR b := by
  intro c hc' ν hν k
  obtain ⟨rfl,hs⟩ := hc c hc'
  have e : fmN b c k = w.FM.getD (⟨k,by omega⟩:Fin 6) 0 := by rw [hF]; unfold fmN; rw [hs]; simp
  rw [e]
  have := h ν hν ⟨k,by omega⟩
  fin_cases k <;> exact this
abbrev Blk2 (m u : Fin 13 → Fin 48 → ℝ) (UL UR : Fin 13 → ℝ) (b : ℕ) (l r : Fin 13) (K : ℕ) (FM : List ℕ) : Prop :=
  DigOK (Cr l) (σr l) (eLr l) (eRr l) 1 0 (bN m u b (two m u UL UR l r)) (bE m u b (two m u UL UR l r)) (bS m u b) (fun j => (dig K j:ℝ)) ∧
  DigOK (Cr r) (σr r) (eLr r) (eRr r) (-1) 1 (bN m u b (two m u UL UR l r)) (bE m u b (two m u UL UR l r)) (bS m u b) (fun j => (dig K j:ℝ)) ∧
  ∀ ν ∈ Ib b, ∀ i, |two m u UL UR l r ν i| *S ≤ FM.getD i 0
abbrev Blk1 (m u : Fin 13 → Fin 48 → ℝ) (UL UR : Fin 13 → ℝ) (b : ℕ) (l : Fin 13) (s : ℝ) (K : ℕ) (FM : List ℕ) : Prop :=
  DigOK (Cr l) (σr l) (eLr l) (eRr l) s 0 (bN m u b (one m u UL UR l)) (bE m u b (one m u UL UR l)) (bS m u b) (fun j => (dig K j:ℝ)) ∧
  ∀ ν ∈ Ib b, ∀ i, |one m u UL UR l ν i| *S ≤ FM.getD i 0
/-- all that is needed about the motion -/
structure Mot (m u : Fin 13 → Fin 48 → ℝ) (UL UR : Fin 13 → ℝ) : Prop where
  env : EnvR m u UL UR
  hL : ∀ c, |UL c-Cr c-eLr c| ≤ σr c
  hR : ∀ c, |UR c-Cr c-eRr c| ≤ σr c
abbrev Side (m u : Fin 13 → Fin 48 → ℝ) (c : Fin 13) (sd : ℕ) (B : Finset ℕ) (F : ℕ → Fin 6 → ℝ) : Prop :=
  PolOK (Cr c) (σr c) (eLr c) (eRr c) (fun j => TTt (54*sd+j)) (fun j => TEt (12*sd+j)) (fun j => RTt (18*sd+j)) (fun j => SLt (2*sd+j)) (fun j => SRt (2*sd+j))
    (fun t i => ∑ b ∈ B, bN m u b F t i) (fun t i => ∑ b ∈ B, bE m u b F t i) (fun t => ∑ b ∈ B, bS m u b t)
theorem side2 {c : Fin 13} {sd b b' w sf : ℕ} {s : ℝ} {F : ℕ → Fin 6 → ℝ} {K K' : ℕ} (hb : b ≠ b') (hw : w ≤ 1) (hs : (sf = 1 ∧ s = -1) ∨ (sf = 0 ∧ s = 1))
    (h : DigOK (Cr c) (σr c) (eLr c) (eRr c) s w (bN m u b F) (bE m u b F) (bS m u b) (fun j => (dig K j:ℝ)))
    (h' : DigOK (Cr c) (σr c) (eLr c) (eRr c) s w (bN m u b' F) (bE m u b' F) (bS m u b') (fun j => (dig K' j:ℝ)))
    (hc : chkT (fun j => Nat.add (ndig K j) (ndig K' j)) (fun j => TTt (Nat.add (54*sd) j)) (fun j => TEt (Nat.add (12*sd) j)) (fun j => RTt (Nat.add (18*sd) j)) (fun j => SLt (Nat.add (2*sd) j)) (fun j => SRt (Nat.add (2*sd) j)) (eLt c) (eRt c) sf w = 0) :
    Side m u c sd {b,b'} F := by
  have e₀ : ∀ j < 432, (dig K j:ℝ)+dig K' j = ((Nat.add (ndig K j) (ndig K' j):ℕ):ℝ) := fun j _ => by rw [Nat.add_eq,Nat.cast_add,ndig_eq,ndig_eq]
  have e₁ : ∀ t i, bN m u b F t i+bN m u b' F t i = ∑ b ∈ {b,b'}, bN m u b F t i := fun t i => (sum_pair (f:=fun b => bN m u b F t i) hb).symm
  have e₂ : ∀ t i, bE m u b F t i+bE m u b' F t i = ∑ b ∈ {b,b'}, bE m u b F t i := fun t i => (sum_pair (f:=fun b => bE m u b F t i) hb).symm
  have e₃ : ∀ t, bS m u b t+bS m u b' t = ∑ b ∈ {b,b'}, bS m u b t := fun t => (sum_pair (f:=fun b => bS m u b t) hb).symm
  have g := (DigOK.congr (b:=fun j => ((Nat.add (ndig K j) (ndig K' j):ℕ):ℝ)) (h.add h') hw e₀).fcongr e₁ e₂ e₃
  exact side_ok (div_nonneg (Nat.cast_nonneg _) S_pos.le) hs rfl rfl g hc
theorem side1 {c : Fin 13} {sd b w sf : ℕ} {s : ℝ} {F : ℕ → Fin 6 → ℝ} {K : ℕ} (hw : w ≤ 1) (hs : (sf = 1 ∧ s = -1) ∨ (sf = 0 ∧ s = 1))
    (h : DigOK (Cr c) (σr c) (eLr c) (eRr c) s w (bN m u b F) (bE m u b F) (bS m u b) (fun j => (dig K j:ℝ)))
    (hc : chkT (ndig K) (fun j => TTt (Nat.add (54*sd) j)) (fun j => TEt (Nat.add (12*sd) j)) (fun j => RTt (Nat.add (18*sd) j)) (fun j => SLt (Nat.add (2*sd) j)) (fun j => SRt (Nat.add (2*sd) j)) (eLt c) (eRt c) sf w = 0) :
    Side m u c sd {b} F := by
  have e₀ : ∀ j < 432, (dig K j:ℝ) = ((ndig K j:ℕ):ℝ) := fun j _ => by rw [ndig_eq]
  have e₁ : ∀ t i, bN m u b F t i = ∑ b ∈ {b}, bN m u b F t i := fun t i => (sum_singleton (fun b => bN m u b F t i) b).symm
  have e₂ : ∀ t i, bE m u b F t i = ∑ b ∈ {b}, bE m u b F t i := fun t i => (sum_singleton (fun b => bE m u b F t i) b).symm
  have e₃ : ∀ t, bS m u b t = ∑ b ∈ {b}, bS m u b t := fun t => (sum_singleton (fun b => bS m u b t) b).symm
  have g := (DigOK.congr (b:=fun j => ((ndig K j:ℕ):ℝ)) h hw e₀).fcongr e₁ e₂ e₃
  exact side_ok (div_nonneg (Nat.cast_nonneg _) S_pos.le) hs rfl rfl g hc
end Wits.Gaussian.V14.Red.EP

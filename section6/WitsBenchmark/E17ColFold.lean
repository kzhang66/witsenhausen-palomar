/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17ColNode

@[expose] public section

/-! E.17, force columns: the list of ordinates and the fold over it. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
open Real (exp)
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option exponentiation.threshold 400

/-- Table entry for `|x| ≤ i/50`. -/
def capF (i j : ℕ) : ℕ := f56 (capE i) j
def ordS (G Z : ℤ) : ℤ := G-20*Z
def slotZS (R : ℕ) (G Z : ℤ) (x : Bool) : ℕ → ℕ :=
  slotP R G Z (ordS G Z) (capF Z.natAbs) (capF (((ordS G Z).natAbs+R)/20+1)) x
def termN (e R : ℕ) (G Z : ℤ) : ℕ :=
  pkf 288 14 (slotZS R G Z true)*w₁N (aN e (gau (20*Z.natAbs))) (gau (ordS G Z).natAbs)+
  pkf 288 14 (slotZS R G Z false)*w₀N (aN e (gau (20*Z.natAbs))) (gau (ordS G Z).natAbs)

def tot (e : ℕ) : Cells → ℕ
  | .nil => 0
  | .cons p q K₁ K₀ t => K₁*w₁N (aN e p) q+K₀*w₀N (aN e p) q+tot e t
def cellsOf (R : ℕ) (G : ℤ) : ℕ → ℤ → Cells → Cells
  | 0,_,l => l
  | n+1,Z,l => cellsOf R G n (Z+1) (.cons (gau (20*Z.natAbs)) (gau (ordS G Z).natAbs)
      (pkf 288 14 (slotZS R G Z true)) (pkf 288 14 (slotZS R G Z false)) l)

theorem tot_cells (e R : ℕ) (G : ℤ) : ∀ (n : ℕ) (Z : ℤ) (l : Cells),
    tot e (cellsOf R G n Z l) = tot e l+∑ i ∈ Finset.range n, termN e R G (Z+i)
  | 0,Z,l => by simp [cellsOf]
  | n+1,Z,l => by
    rw [cellsOf,tot_cells e R G n (Z+1),Finset.sum_range_succ',tot]
    have : ∀ i : ℕ, Z+1+(i:ℤ) = Z+((i+1:ℕ):ℤ) := fun i => by push_cast;ring
    simp only [this]
    rw [Nat.cast_zero,add_zero]
    unfold termN
    ring

theorem rowF_step (R : ℕ) (G : ℤ) (n : ℕ) (Z : ℤ) (l : Cells) (k : Cells → Bool) :
    rowF R G (n+1) Z l k = cellF R G Z (ordS G Z) (capF Z.natAbs 0) (capF Z.natAbs 1) (capF Z.natAbs 2) (capF Z.natAbs 3)
      (capF (((ordS G Z).natAbs+R)/20+1) 0) (capF (((ordS G Z).natAbs+R)/20+1) 1)
      (capF (((ordS G Z).natAbs+R)/20+1) 2) (capF (((ordS G Z).natAbs+R)/20+1) 3) fun K₁ K₀ =>
      rowF R G n (Z+1) (.cons (gau (20*Z.natAbs)) (gau (ordS G Z).natAbs) K₁ K₀ l) k := by
  have h : rowF R G (n+1) Z l k =
      seqZ (za G (zm (Int.negSucc 19) Z)) fun S => seqN (zn Z) fun z => seqN (zn S) fun s =>
      seqN (capE z) fun A => seqN (capE (Nat.succ (Nat.div (Nat.add s R) 20))) fun B =>
      seqN (f56 A 0) fun a₀ => seqN (f56 A 1) fun a₁ => seqN (f56 A 2) fun a₂ => seqN (f56 A 3) fun a₃ =>
      seqN (f56 B 0) fun b₀ => seqN (f56 B 1) fun b₁ => seqN (f56 B 2) fun b₂ => seqN (f56 B 3) fun b₃ =>
      cellF R G Z S a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ fun K₁ K₀ =>
      seqN (gau (Nat.mul 20 z)) fun p => seqN (gau s) fun q =>
      seqZ (za Z (Int.ofNat 1)) fun Z' => rowF R G n Z' (Cells.cons p q K₁ K₀ l) k := rfl
  have hS : G+(Int.negSucc 19)*Z = ordS G Z := by unfold ordS;rw [show Int.negSucc 19 = -20 from rfl];ring
  rw [h]
  simp only [seqZ_eq,seqN_eq,zn_eq,zm_eq,za_eq]
  rw [hS]
  rfl

theorem rowF_ok {R : ℕ} {G : ℤ} : ∀ (n : ℕ) (Z : ℤ) (l : Cells) (k : Cells → Bool),
    rowF R G n Z l k = true → (∀ i < n, ∀ x, InRange (slotZS R G (Z+(i:ℕ)) x)) ∧ k (cellsOf R G n Z l) = true
  | 0,Z,l,k,h => ⟨fun i hi => absurd hi (Nat.not_lt_zero _),h⟩
  | n+1,Z,l,k,h => by
    rw [rowF_step] at h
    obtain ⟨h₁,h₀,h⟩ := cellF_ok (a:=capF Z.natAbs) (b:=capF (((ordS G Z).natAbs+R)/20+1)) h
    obtain ⟨r,h⟩ := rowF_ok n (Z+1) _ k h
    refine ⟨fun i hi x => ?_,h⟩
    cases i with
    | zero =>
      rw [Nat.cast_zero,add_zero]
      cases x
      · exact h₀
      exact h₁
    | succ i =>
      have := r i (by omega) x
      rwa [show Z+1+(i:ℤ) = Z+((i+1:ℕ):ℤ) by push_cast;ring] at this

theorem foldF_cons (e p q K₁ K₀ : ℕ) (t : Cells) (acc : ℕ) (k : ℕ → Bool) :
    foldF e (.cons p q K₁ K₀ t) acc k = foldF e t (acc+(K₁*w₁N (aN e p) q+K₀*w₀N (aN e p) q)) k := by
  unfold foldF
  simp only [seqN_eq]
  rfl
theorem foldF_eq (e : ℕ) : ∀ (l : Cells) (acc : ℕ) (k : ℕ → Bool), foldF e l acc k = k (acc+tot e l)
  | .nil,acc,k => rfl
  | .cons p q K₁ K₀ t,acc,k => by
    rw [foldF_cons,foldF_eq e t,tot,add_assoc]

/-! ### The digits -/
theorem M288_eq : M288 = 2^288-1 := by unfold M288;norm_num
theorem digF_eq (A i : ℕ) : digF A i = dig 288 A i := by
  unfold digF dig
  rw [M288_eq]
  rfl

/-- The sum in slot `i`. -/
def digS (e R : ℕ) (G lo : ℤ) (m i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, (slotZS R G (lo+(j:ℕ)) true i*w₁N (aN e (gau (20*(lo+(j:ℕ)).natAbs))) (gau (ordS G (lo+(j:ℕ))).natAbs)+
    slotZS R G (lo+(j:ℕ)) false i*w₀N (aN e (gau (20*(lo+(j:ℕ)).natAbs))) (gau (ordS G (lo+(j:ℕ))).natAbs))

theorem TOP_val : TOP = 2*BIAS-1 := by unfold TOP BIAS;norm_num

theorem digS_lt {e R : ℕ} {G lo : ℤ} {m : ℕ} (hm : m ≤ 1151)
    (hr : ∀ i < m, ∀ x, InRange (slotZS R G (lo+(i:ℕ)) x))
    (hq : ∀ i < m, gau (ordS G (lo+(i:ℕ))).natAbs ≤ 2^129) {i : ℕ} (hi : i < 14) :
    digS e R G lo m i < 2^288 := by
  have h : digS e R G lo m i ≤ ∑ j ∈ Finset.range m, TOP*2^129 := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have h₁ := (hr j hj' true i hi).2
    have h₀ := (hr j hj' false i hi).2
    refine (Nat.add_le_add (Nat.mul_le_mul_right _ h₁) (Nat.mul_le_mul_right _ h₀)).trans ?_
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left _ ((w_total _ _).trans (hq j hj'))
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at h
  refine lt_of_le_of_lt (h.trans (Nat.mul_le_mul_right _ hm)) ?_
  unfold TOP
  norm_num

theorem digits {e R : ℕ} {G lo : ℤ} {m : ℕ} (hm : m ≤ 1151)
    (hr : ∀ i < m, ∀ x, InRange (slotZS R G (lo+(i:ℕ)) x))
    (hq : ∀ i < m, gau (ordS G (lo+(i:ℕ))).natAbs ≤ 2^129) {i : ℕ} (hi : i < 14) :
    digF (tot e (cellsOf R G m lo .nil)) i = digS e R G lo m i := by
  have h : tot e (cellsOf R G m lo .nil) = pkf 288 14 (digS e R G lo m) := by
    rw [tot_cells,tot,zero_add]
    exact pkf_sum (Finset.range m) 288 14 (fun j => slotZS R G (lo+(j:ℕ)) true) (fun j => slotZS R G (lo+(j:ℕ)) false)
      (fun j => w₁N (aN e (gau (20*(lo+(j:ℕ)).natAbs))) (gau (ordS G (lo+(j:ℕ))).natAbs))
      (fun j => w₀N (aN e (gau (20*(lo+(j:ℕ)).natAbs))) (gau (ordS G (lo+(j:ℕ))).natAbs))
  rw [digF_eq,h]
  exact dig_pkf 288 14 _ (fun i hi => digS_lt hm hr hq hi) i hi
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col

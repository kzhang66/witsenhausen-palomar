/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17ColOk

@[expose] public section

/-! E.17, force columns: the whole fast test of a block passes only if the plain test `pieceF` passes. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rc
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 400

/-! ### The plain test succeeds when the slots are in the range -/
theorem packF_of {s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ : ℕ} {k : ℕ → Bool}
    (h : InRange (slotsOf s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃)) :
    packF s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ k = k (pkf 288 14 (slotsOf s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃)) := by
  have l : ∀ {x y : ℕ}, x ≤ y → Nat.ble x y = true := fun h => Nat.ble_eq_true_of_le h
  have c1 : 1 ≤ s₁ ∧ s₁ ≤ TOP := h 1 (by norm_num)
  have c2 : 1 ≤ s₂ ∧ s₂ ≤ TOP := h 2 (by norm_num)
  have c3 : 1 ≤ s₃ ∧ s₃ ≤ TOP := h 3 (by norm_num)
  have c4 : 1 ≤ s₄ ∧ s₄ ≤ TOP := h 4 (by norm_num)
  have c5 : 1 ≤ s₅ ∧ s₅ ≤ TOP := h 0 (by norm_num)
  have c6 : 1 ≤ s₆ ∧ s₆ ≤ TOP := h 6 (by norm_num)
  have c7 : 1 ≤ s₇ ∧ s₇ ≤ TOP := h 7 (by norm_num)
  have c8 : 1 ≤ s₈ ∧ s₈ ≤ TOP := h 8 (by norm_num)
  have c9 : 1 ≤ s₉ ∧ s₉ ≤ TOP := h 9 (by norm_num)
  have c10 : 1 ≤ s₁₀ ∧ s₁₀ ≤ TOP := h 10 (by norm_num)
  have c11 : 1 ≤ s₁₁ ∧ s₁₁ ≤ TOP := h 11 (by norm_num)
  have c12 : 1 ≤ s₁₂ ∧ s₁₂ ≤ TOP := h 12 (by norm_num)
  have c13 : 1 ≤ s₁₃ ∧ s₁₃ ≤ TOP := h 13 (by norm_num)
  refine Eq.trans ?_ (congrArg k pack_eq)
  unfold packF
  simp only [seqN_eq]
  rw [l c1.1,l c1.2,l c2.1,l c2.2,l c3.1,l c3.2,l c4.1,l c4.2,l c5.1,l c5.2,l c6.1,l c6.2,l c7.1,l c7.2,l c8.1,l c8.2,
    l c9.1,l c9.2,l c10.1,l c10.2,l c11.1,l c11.2,l c12.1,l c12.2,l c13.1,l c13.2]
  rfl
theorem partF_of {R : ℕ} {G Z S : ℤ} {a b : ℕ → ℕ} {x : Bool} {k : ℕ → Bool} (h : InRange (slotP R G Z S a b x)) :
    partF (midN a b) (rhoN a b) (eP R S x) (Pz G Z S).natAbs (dPz R G Z S) (Pm R G Z S) (Pz G Z S)
      (Lz G Z S (bl x) 0) (Lz G Z S (bl x) 1) (Lz G Z S (bl x) 2) (Lz G Z S (bl x) 3)
      (Rz G Z S (br x) 0) (Rz G Z S (br x) 1) (Rz G Z S (br x) 2) (Rz G Z S (br x) 3)
      (VL G Z S (bl x)) (dL R G Z S a b (bl x)) (VR G Z S (br x)) (dR R G Z S a b (br x)) k =
    k (pkf 288 14 (slotP R G Z S a b x)) := by
  unfold partF
  simp only [seqN_eq,liftF_eq,zm_eq,u0_eq]
  exact packF_of h
theorem cellF_of {R : ℕ} {G Z S : ℤ} {a b : ℕ → ℕ} {k : ℕ → ℕ → Bool} (h₁ : InRange (slotP R G Z S a b true))
    (h₀ : InRange (slotP R G Z S a b false)) :
    cellF R G Z S (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) k =
      k (pkf 288 14 (slotP R G Z S a b true)) (pkf 288 14 (slotP R G Z S a b false)) := by
  unfold cellF
  rw [chainZ,chainS,absF_eq,absF_eq,radF_eq,polyF_eq]
  simp only [seqN_eq]
  rw [kapF_eq]
  simp only [seqZ_eq,zm_eq,za_eq,Nat.add_eq,Nat.mul_eq,u0_eq,mx_eq,Int.ofNat_eq_coe,Nat.cast_ofNat]
  rw [sideL_eq R G Z S a b _ (epsL_zero R G Z S a) (epsL_one R G Z S a)]
  rw [sideR_eq R G Z S a b _ (epsR_zero R G Z S b) (epsR_one R G Z S b)]
  exact (partF_of (x:=true) h₁).trans (partF_of (x:=false) h₀)
theorem rowF_of {R : ℕ} {G : ℤ} : ∀ (n : ℕ) (Z : ℤ) (l : Cells) (k : Cells → Bool),
    (∀ i < n, ∀ x, InRange (slotZS R G (Z+(i:ℕ)) x)) → rowF R G n Z l k = k (cellsOf R G n Z l)
  | 0,_,_,_,_ => rfl
  | n+1,Z,l,k,h => by
    have h0 := h 0 (by omega)
    rw [Nat.cast_zero,add_zero] at h0
    rw [rowF_step]
    refine (cellF_of (a:=capF Z.natAbs) (b:=capF (((ordS G Z).natAbs+R)/20+1)) (h0 true) (h0 false)).trans ?_
    refine (rowF_of n (Z+1) _ k fun i hi x => ?_).trans rfl
    have := h (i+1) (by omega) x
    rwa [show Z+((i+1:ℕ):ℤ) = Z+1+(i:ℤ) by push_cast;ring] at this

/-! ### The fast row -/
theorem w1_ok {R G zp zn : ℕ} {Z : ℤ} {κ : ℕ → ℕ → ℕ → ℕ → Bool} (hZ : Z = (zp:ℤ)-zn) (z0 : zp = 0 ∨ zn = 0)
    (h : w1 R G zp zn (fun p q ok K₁ K₀ => Bool.rec (motive := fun _ => Bool) false (κ p q K₁ K₀)
      (Nat.ble ok 1393796574908163946345982392040522594123776)) = true) :
    (∀ x, InRange (slotZS R G Z x)) ∧ κ (gau (20*Z.natAbs)) (gau (ordS G Z).natAbs)
      (pkf 288 14 (slotZS R G Z true)) (pkf 288 14 (slotZS R G Z false)) = true := by
  obtain ⟨sp,hsp⟩ : ∃ sp, sp = Nat.sub (Nat.add G (Nat.mul 20 zn)) (Nat.mul 20 zp) := ⟨_,rfl⟩
  obtain ⟨sn,hsn⟩ : ∃ sn, sn = Nat.sub (Nat.mul 20 zp) (Nat.add G (Nat.mul 20 zn)) := ⟨_,rfl⟩
  have e₁ : sp = (G+20*zn)-20*zp := hsp
  have e₂ : sn = 20*zp-(G+20*zn) := hsn
  have hS : ordS G Z = (sp:ℤ)-sn := by unfold ordS;omega
  have s0 : sp = 0 ∨ sn = 0 := by omega
  have az : Nat.add zp zn = Z.natAbs := by change zp+zn = _;omega
  have as : Nat.add sp sn = (ordS G Z).natAbs := by rw [hS];change sp+sn = _;omega
  unfold w1 at h
  rw [←hsp,←hsn] at h
  unfold w2 at h
  rw [az,as] at h
  obtain ⟨h₁,h₀,h⟩ := fast_ok (κ:=κ (gau (20*Z.natAbs)) (gau (ordS G Z).natAbs)) hZ hS z0 s0 h
  exact ⟨fun x => by cases x;exact h₀;exact h₁,h⟩
theorem rowN_ok {R G Tp Tn : ℕ} (h0 : Tp = 0 ∨ Tn = 0) : ∀ (n : ℕ) (l : Cells) (k : Cells → Bool), rowN R G Tp Tn n l k = true →
    (∀ i < n, ∀ x, InRange (slotZS R G ((Tp:ℤ)-Tn-n+(i:ℕ)) x)) ∧ k (cellsOf R G n ((Tp:ℤ)-Tn-n) l) = true
  | 0,_,_,h => ⟨fun i hi => absurd hi (Nat.not_lt_zero _),h⟩
  | n+1,l,k,h => by
    have h : w1 R G (Nat.sub Tp (Nat.succ (Nat.add Tn n))) (Nat.sub (Nat.succ (Nat.add Tn n)) Tp) (fun p q ok K₁ K₀ =>
      Bool.rec (motive := fun _ => Bool) false (rowN R G Tp Tn n (Cells.cons p q K₁ K₀ l) k)
        (Nat.ble ok 1393796574908163946345982392040522594123776)) = true := h
    have hZ : (Tp:ℤ)-Tn-((n+1:ℕ):ℤ) = ((Nat.sub Tp (Nat.succ (Nat.add Tn n)):ℕ):ℤ)-((Nat.sub (Nat.succ (Nat.add Tn n)) Tp:ℕ):ℤ) := by
      change _ = ((Tp-(Tn+n+1):ℕ):ℤ)-(((Tn+n+1)-Tp:ℕ):ℤ);omega
    obtain ⟨r,h⟩ := w1_ok (κ:=fun p q K₁ K₀ => rowN R G Tp Tn n (Cells.cons p q K₁ K₀ l) k) hZ
      (by change Tp-(Tn+n+1) = 0 ∨ (Tn+n+1)-Tp = 0;omega) h
    obtain ⟨r',h⟩ := rowN_ok h0 n _ k h
    have e : (Tp:ℤ)-Tn-((n+1:ℕ):ℤ)+1 = (Tp:ℤ)-Tn-n := by push_cast;ring
    refine ⟨fun i hi x => ?_,?_⟩
    · cases i with
      | zero => rw [Nat.cast_zero,add_zero];exact r x
      | succ i =>
        have := r' i (by omega) x
        rwa [←e,show (Tp:ℤ)-Tn-((n+1:ℕ):ℤ)+1+(i:ℤ) = (Tp:ℤ)-Tn-((n+1:ℕ):ℤ)+((i+1:ℕ):ℤ) by push_cast;ring] at this
    rw [cellsOf,e]
    exact h

/-! ### The fold and the block -/
theorem foldN_eq (e : ℕ) : ∀ l : Cells, foldN e l = tot e l
  | .nil => rfl
  | .cons p q K₁ K₀ t => by
    have h : foldN e (.cons p q K₁ K₀ t) = foldN e t+(K₁*w₁N (aN e p) q+K₀*w₀N (aN e p) q) := rfl
    rw [h,foldN_eq e t,tot,Nat.add_comm]
theorem nodesN_eq (l : Cells) (n₀ V : ℕ) : ∀ k, nodesN l n₀ V k = nodesF l n₀ V k
  | 0 => rfl
  | k+1 => by
    have h : ∀ (r : Bool), cond (seqN (nodE (Nat.add n₀ k)) fun N => seqN (Nat.land N M160) fun e =>
      seqN (Nat.mul 2097152000 (Nat.land (Nat.shiftRight N 160) M64)) fun u₁ =>
      seqN (Nat.mul 2097152000 (Nat.land (Nat.shiftRight N 224) M64)) fun u₂ =>
      seqN (Nat.shiftLeft (Nat.mul (Nat.add (Nat.shiftRight (Nat.mul e 18) 128) 7702) T70) 112) fun T =>
      seqN (Nat.land (Nat.shiftRight V (Nat.mul 336 k)) M336) fun v =>
      finF T u₁ u₂ v (foldN e l)) r false = cond (seqN (nodE (Nat.add n₀ k)) fun N => seqN (Nat.land N M160) fun e =>
      seqN (Nat.mul 2097152000 (Nat.land (Nat.shiftRight N 160) M64)) fun u₁ =>
      seqN (Nat.mul 2097152000 (Nat.land (Nat.shiftRight N 224) M64)) fun u₂ =>
      seqN (Nat.shiftLeft (Nat.mul (Nat.add (Nat.shiftRight (Nat.mul e 18) 128) 7702) T70) 112) fun T =>
      seqN (Nat.land (Nat.shiftRight V (Nat.mul 336 k)) M336) fun v =>
      foldF e l 0 (finF T u₁ u₂ v)) r false := fun r => by
        simp only [seqN_eq,foldF_eq,foldN_eq,Nat.zero_add]
    exact (h (nodesN l n₀ V k)).trans (by rw [nodesN_eq l n₀ V k];rfl)

/-- The fast test implies the old one, with the same data. -/
theorem pieceN_ok {R G : ℕ} {lo : ℤ} {m n₀ V k : ℕ} (h : pieceN R G lo m n₀ V k = true) : pieceF R G lo m n₀ V k = true := by
  unfold pieceN at h
  obtain ⟨hr,h⟩ := cond_true h
  unfold pieceF
  rw [hr]
  have h0 : Int.toNat (za lo (Int.ofNat m)) = 0 ∨ Int.toNat (Int.neg (za lo (Int.ofNat m))) = 0 := by
    change _ ∨ Int.toNat (-(za lo (Int.ofNat m))) = 0;omega
  obtain ⟨r,h⟩ := rowN_ok h0 m _ _ h
  have e : ((Int.toNat (za lo (Int.ofNat m)):ℕ):ℤ)-((Int.toNat (Int.neg (za lo (Int.ofNat m))):ℕ):ℤ)-(m:ℤ) = lo := by
    change ((Int.toNat (za lo (Int.ofNat m)):ℕ):ℤ)-((Int.toNat (-(za lo (Int.ofNat m))):ℕ):ℤ)-(m:ℤ) = lo
    rw [za_eq,Int.ofNat_eq_coe]
    omega
  rw [e] at r h
  rw [nodesN_eq] at h
  exact (rowF_of m lo .nil _ r).trans h
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rc

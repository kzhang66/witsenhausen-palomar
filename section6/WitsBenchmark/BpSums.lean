/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpSide

@[expose] public section

/-! The row sums of the evaluator are the six digit vectors of `SX`. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
theorem mT_eq : mT = vs 32 fun _ => 2^224-2^116 := by
  have : mT = rep (2^224-2^116) 32 := by decide +kernel
  rw [this,rep_eq]
theorem mA_eq : mA = vs 32 fun _ => 2^232-2^96 := by
  have : mA = rep (2^232-2^96) 32 := by decide +kernel
  rw [this,rep_eq]
theorem mB_eq : mB = vs 32 fun _ => 2^512-2^328 := by
  have : mB = rep (2^512-2^328) 32 := by decide +kernel
  rw [this,rep_eq]
theorem getD_mapped (l : List ℕ) (f : ℕ → ℕ) (h0 : f 0 = 0) (i : ℕ) : (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases l[i]? with
  | none => exact h0.symm
  | some a => rfl
theorem fl_zero (m b : ℕ) : fl m b 0 = 0 := by
  rw [fl,shr]
  change (0&&&m)/2^b = 0
  rw [Nat.zero_and,Nat.zero_div]
theorem tabS_get {c : ℝ} (hc : CC c) (i : ℕ) : (tabS table 1600).getD i 0 = if i < 1600 then vs 32 (t2 i) else 0 := by
  rw [tabS_eq,getD_mapped _ _ (fl_zero _ _)]
  split
  · next h =>
    have e : (table.take 1600).getD i 0 = table.getD i 0 := by
      rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt h]
    rw [e,table_get,mT_eq]
    refine (fl_vs (by norm_num : 32 ≤ 52) (by norm_num) (by norm_num) fun r _ => (tau_lt hc i r).trans (by rw [Xb_eq];norm_num)).trans (vs_congr fun r _ => ?_)
    rw [Nat.mod_eq_of_lt (tau_lt hc i r),t2]
  · next h =>
    have e : (table.take 1600).getD i 0 = 0 := by
      refine List.getD_eq_default _ _ ?_
      rw [List.length_take]
      omega
    rw [e,fl_zero]
theorem table_len : table.length = 2350 := by rw [table_eq,List.length_map,List.length_range]
theorem tabS_len : (tabS table 1600).length = 1600 := by
  rw [tabS_eq,List.length_map,List.length_take,table_len]
  rfl
theorem sq2_eq (L : ℕ) : sq2 L = L+L*L/2^96*2^232 := by unfold sq2; rw [shl,shr,addE,mulE]
set_option maxRecDepth 20000 in
/-- the two fields of a sum of packed receivers -/
theorem fields {c : ℝ} (hc : CC c) {J : Finset ℕ} (hJ : J ⊆ range 1600) {L g : ℕ → ℕ} (hL : ∀ j ∈ J, L j ≤ 110*2^96) (hg : ∑ j ∈ J, g j ≤ 1279200) :
    fl mA 96 (∑ j ∈ J, vs 32 (t2 j)*sq2 (L j)*g j) = vs 32 (fR J 96 fun j => g j*L j) ∧
    fl mB 328 (∑ j ∈ J, vs 32 (t2 j)*sq2 (L j)*g j) = vs 32 (fR J 96 fun j => g j*(L j*L j/2^96)) := by
  have e1 : ∑ j ∈ J, vs 32 (t2 j)*sq2 (L j)*g j = vs 32 fun r => (∑ j ∈ J, t2 j r*(g j*L j))+2^232*∑ j ∈ J, t2 j r*(g j*(L j*L j/2^96)) := by
    have : ∀ j ∈ J, vs 32 (t2 j)*sq2 (L j)*g j = vs 32 fun r => t2 j r*(g j*L j)+2^232*(t2 j r*(g j*(L j*L j/2^96))) := by
      intro j _
      rw [mul_assoc,mul_comm,vs_mul]
      refine vs_congr fun r _ => ?_
      rw [sq2_eq]
      ring
    rw [sum_congr rfl this,vs_sum]
    refine vs_congr fun r _ => ?_
    rw [sum_add_distrib,mul_sum]
  have b1 (r : ℕ) : ∑ j ∈ J, t2 j r*(g j*L j) < 2^232 := by
    have : ∑ j ∈ J, t2 j r*(g j*L j) ≤ ∑ j ∈ J, g j*(2^108*(110*2^96)) := sum_le_sum fun j hj => by
      calc t2 j r*(g j*L j) = g j*(t2 j r*L j) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul (t2_le hc j r) (hL j hj))
    rw [←sum_mul] at this
    refine lt_of_le_of_lt (this.trans (Nat.mul_le_mul_right _ hg)) (by norm_num)
  have b2 (r : ℕ) : ∑ j ∈ J, t2 j r*(g j*(L j*L j/2^96)) < 2^240 := by
    have : ∑ j ∈ J, t2 j r*(g j*(L j*L j/2^96)) ≤ ∑ j ∈ J, g j*(2^108*(12100*2^96)) := sum_le_sum fun j hj => by
      have h1 : L j*L j/2^96 ≤ 12100*2^96 := by
        refine Nat.div_le_of_le_mul ((Nat.mul_le_mul (hL j hj) (hL j hj)).trans ?_)
        norm_num
      calc t2 j r*(g j*(L j*L j/2^96)) = g j*(t2 j r*(L j*L j/2^96)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul (t2_le hc j r) h1)
    rw [←sum_mul] at this
    refine lt_of_le_of_lt (this.trans (Nat.mul_le_mul_right _ hg)) (by norm_num)
  have b3 (r : ℕ) (_ : r < 32) : (∑ j ∈ J, t2 j r*(g j*L j))+2^232*(∑ j ∈ J, t2 j r*(g j*(L j*L j/2^96))) < Xb := by
    have h1 := b1 r
    have h2 := b2 r
    generalize ∑ j ∈ J, t2 j r*(g j*L j) = a at *
    generalize ∑ j ∈ J, t2 j r*(g j*(L j*L j/2^96)) = b at *
    rw [Xb_eq]
    omega
  rw [e1,mA_eq,mB_eq]
  constructor
  · refine (fl_vs le_rfl (by norm_num) (by norm_num) b3).trans (vs_congr fun r _ => ?_)
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (b1 r),fR]
  · refine (fl_vs le_rfl (by norm_num) (by norm_num) b3).trans (vs_congr fun r hr => ?_)
    have h3 := b3 r hr
    rw [Xb_eq] at h3
    rw [Nat.mod_eq_of_lt h3,fR,show (2:ℕ)^328 = 2^232*2^96 by norm_num,←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (b1 r),zero_add]
theorem sum_getD (T : List ℕ) (j0 n : ℕ) (hn : T.length = n-j0) (f : ℕ → ℕ → ℕ) : ∑ i ∈ range T.length, f (T.getD i 0) (j0+i) = ∑ j ∈ Ico j0 n, f (T.getD (j-j0) 0) j := by
  rw [sum_Ico_eq_sum_range,hn]
  exact sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel_left]
set_option maxRecDepth 20000 in
theorem sums_eq {c : ℝ} (hc : CC c) {T H1 H2 : List ℕ} {j0 : ℕ} {L : ℕ → ℕ} (hT : ∀ i < 1600-j0, T.getD i 0 = vs 32 (t2 (j0+i))) (hlen : T.length = 1600-j0)
    (h1 : ∀ i < H1.length, H1.getD i 0 = sq2 (L (j0+i))) (h2 : ∀ i < H2.length, H2.getD i 0 = sq2 (L (j0+(H1.length+i))))
    (hcov : 1600 ≤ j0+H1.length+H2.length) (hL : ∀ j ∈ Ico j0 1600, L j ≤ 110*2^96) :
    sums H1 H2 T j0 (sumL T) (zC T j0) = SX (Ico j0 1600) L := by
  have hJ : Ico j0 1600 ⊆ range 1600 := fun j hj => mem_range.mpr (mem_Ico.mp hj).2
  have w0 (i) (hi : T.length ≤ i) : T.getD i 0 = 0 := List.getD_eq_default _ _ hi
  have hz : zA (fun _ => nat_lit 0) [] H2 = 0 := rfl
  have hz' (j : ℕ) : zB (fun _ _ => nat_lit 0) [] H2 j = 0 := rfl
  have eA : zA (fun T => zA (fun _ => nat_lit 0) T H2) T H1 = ∑ i ∈ range T.length, T.getD i 0*sq2 (L (j0+i)) := by
    rw [zA_eq _ hz,zA_eq _ rfl]
    change _+(_+0) = _
    have e2 : ∑ i ∈ range H2.length, (T.drop H1.length).getD i 0*H2.getD i 0 = ∑ i ∈ range H2.length, T.getD (H1.length+i) 0*H2.getD i 0 :=
      sum_congr rfl fun i _ => by rw [getD_drop]
    rw [add_zero,e2]
    exact two_windows (fun i => T.getD i 0) H1.length H2.length _ _ (fun i hi => w0 i (by omega)) T.length _ h1 h2 w0
  have eB : zB (fun T j => zB (fun _ _ => nat_lit 0) T H2 j) T H1 j0 = ∑ i ∈ range T.length, T.getD i 0*sq2 (L (j0+i))*(j0+i) := by
    rw [zB_eq _ hz',zB_eq _ fun _ => rfl]
    change _+(_+0) = _
    have e2 : ∑ i ∈ range H2.length, (T.drop H1.length).getD i 0*H2.getD i 0*(j0+H1.length+i) = ∑ i ∈ range H2.length, T.getD (H1.length+i) 0*(H2.getD i 0*(j0+(H1.length+i))) :=
      sum_congr rfl fun i _ => by rw [getD_drop,mul_assoc,add_assoc]
    have e3 : ∑ i ∈ range H1.length, T.getD i 0*H1.getD i 0*(j0+i) = ∑ i ∈ range H1.length, T.getD i 0*(H1.getD i 0*(j0+i)) :=
      sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [add_zero,e2,e3]
    refine (two_windows (fun i => T.getD i 0) H1.length H2.length _ _ (fun i hi => w0 i (by omega)) T.length (fun i => sq2 (L (j0+i))*(j0+i)) (fun i hi => by rw [h1 i hi])
      (fun i hi => by rw [h2 i hi]) w0).trans (sum_congr rfl fun i _ => (mul_assoc _ _ _).symm)
  have hT' (j) (hj : j ∈ Ico j0 1600) : T.getD (j-j0) 0 = vs 32 (t2 j) := by
    obtain ⟨a,b⟩ := mem_Ico.mp hj
    rw [hT _ (by omega),Nat.add_sub_cancel' a]
  have eA' : zA (fun T => zA (fun _ => nat_lit 0) T H2) T H1 = ∑ j ∈ Ico j0 1600, vs 32 (t2 j)*sq2 (L j)*1 := by
    rw [eA,sum_getD T j0 1600 hlen fun a j => a*sq2 (L j)]
    exact sum_congr rfl fun j hj => by rw [hT' j hj,mul_one]
  have eB' : zB (fun T j => zB (fun _ _ => nat_lit 0) T H2 j) T H1 j0 = ∑ j ∈ Ico j0 1600, vs 32 (t2 j)*sq2 (L j)*j := by
    rw [eB,sum_getD T j0 1600 hlen fun a j => a*sq2 (L j)*j]
    exact sum_congr rfl fun j hj => by rw [hT' j hj]
  have ea : sumL T = vs 32 (fR (Ico j0 1600) 0 fun _ => 1) := by
    rw [sumL_eq,sum_getD T j0 1600 hlen fun a _ => a,sum_congr rfl hT',vs_sum]
    exact vs_congr fun r _ => by rw [fR,pow_zero,Nat.div_one];exact sum_congr rfl fun j _ => (mul_one _).symm
  have eb : zC T j0 = vs 32 (fR (Ico j0 1600) 0 fun j => j) := by
    rw [zC_eq,sum_getD T j0 1600 hlen fun a j => a*j,sum_congr rfl fun j hj => by rw [hT' j hj,mul_comm,vs_mul],vs_sum]
    exact vs_congr fun r _ => by rw [fR,pow_zero,Nat.div_one];exact sum_congr rfl fun j _ => mul_comm _ _
  have g1 : ∑ j ∈ Ico j0 1600, 1 ≤ 1279200 := by
    rw [sum_const,smul_eq_mul,mul_one,Nat.card_Ico]
    omega
  have g2 : ∑ j ∈ Ico j0 1600, j ≤ 1279200 := (sum_le_sum_of_subset hJ).trans (by rw [sum_range_id])
  obtain ⟨a1,a2⟩ := fields hc hJ hL g1
  obtain ⟨b1,b2⟩ := fields hc hJ hL g2
  have e : sums H1 H2 T j0 (sumL T) (zC T j0) = S6.mk (sumL T) (fl mA 96 (zA (fun T => zA (fun _ => nat_lit 0) T H2) T H1)) (fl mB 328 (zA (fun T => zA (fun _ => nat_lit 0) T H2) T H1))
      (zC T j0) (fl mA 96 (zB (fun T j => zB (fun _ _ => nat_lit 0) T H2 j) T H1 j0)) (fl mB 328 (zB (fun T j => zB (fun _ _ => nat_lit 0) T H2 j) T H1 j0)) := by
    simp only [sums,seqN_eq]
  rw [e,eA',eB',a1,a2,b1,b2,ea,eb,SX]
  simp only [one_mul]
end Bp

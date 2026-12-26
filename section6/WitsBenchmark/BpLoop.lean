/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpInt_M

public import Mathlib.Data.List.GetD

@[expose] public section

/-! The loops of the evaluator as finite sums and lists. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
theorem shl (a b : ℕ) : Nat.shiftLeft a b = a*2^b := Nat.shiftLeft_eq _ _
theorem shr (a b : ℕ) : Nat.shiftRight a b = a/2^b := Nat.shiftRight_eq_div_pow _ _
theorem shX (a : ℕ) : Nat.shiftLeft a (nat_lit 512) = a*Xb := Nat.shiftLeft_eq _ _
theorem a135 (a : ℕ) : Nat.add a (nat_lit 135) = a+135 := rfl
theorem addE (a b : ℕ) : Nat.add a b = a+b := rfl
theorem mulE (a b : ℕ) : Nat.mul a b = a*b := rfl
theorem divE (a b : ℕ) : Nat.div a b = a/b := rfl
theorem subE (a b : ℕ) : Nat.sub a b = a-b := rfl
theorem succE (a : ℕ) : Nat.succ a = a+1 := rfl
/-! ### Table -/
def pr (p j : ℕ) : ℕ → ℕ | 0 => p | r+1 => pr p j r*j/(135*(r+1))
theorem tvec_succ (n j p d : ℕ) : tvec (n+1) j p d = Nat.add p (Nat.shiftLeft (tvec n j (Nat.div (Nat.mul p j) (Nat.add d (nat_lit 135)))
    (Nat.add d (nat_lit 135))) (nat_lit 512)) := rfl
theorem tvec_eq (n j p m : ℕ) : tvec n j (pr p j m) (135*m) = vs n fun r => pr p j (m+r) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    have h : pr p j m*j/(135*m+135) = pr p j (m+1) := by rw [pr,mul_add,mul_one]
    rw [tvec_succ,a135,mulE,divE,addE,h,show 135*m+135 = 135*(m+1) by ring,ih,shX,vs_succ,mul_comm]
    congr 2
    exact vs_congr fun r _ => by rw [show m+1+r = m+(r+1) by ring]
def phiS : ℕ → ℕ × ℕ | 0 => (F0,G0) | j+1 => ((phiS j).1*(phiS j).2/2^264,(phiS j).2*G1/2^264)
/-- the digits of the table -/
def tau (j r : ℕ) : ℕ := if j < 2350 then pr ((phiS j).1/2^40) j r else 0
theorem tabR_succ (n j f r : ℕ) (acc : List ℕ) : tabR (n+1) j f r acc = seqN (tvec (nat_lit 52) j (Nat.shiftRight f (nat_lit 40)) (nat_lit 0)) fun T =>
      seqN (Nat.shiftRight (Nat.mul f r) (nat_lit 264)) fun f => seqN (Nat.shiftRight (Nat.mul r G1) (nat_lit 264)) fun r =>
      tabR n (Nat.succ j) f r (List.cons T acc) := rfl
theorem tabR_eq (n j : ℕ) (acc : List ℕ) : tabR n j (phiS j).1 (phiS j).2 acc =
    ((List.range n).map fun i => vs 52 (pr ((phiS (j+i)).1/2^40) (j+i))).reverse++acc := by
  induction n generalizing j acc with
  | zero => rfl
  | succ n ih =>
    rw [tabR_succ,seqN_eq,seqN_eq,seqN_eq,shr,shr,shr]
    have h : tvec (nat_lit 52) j ((phiS j).1/2^(nat_lit 40)) (nat_lit 0) = vs 52 (pr ((phiS j).1/2^40) j) := by
      refine (tvec_eq 52 j ((phiS j).1/2^40) 0).trans (vs_congr fun r _ => by rw [zero_add])
    rw [h]
    refine (ih (j+1) _).trans ?_
    rw [List.range_succ_eq_map,List.map_cons,List.reverse_cons,List.append_assoc,List.map_map]
    simp only [Function.comp_def,add_zero,Nat.succ_eq_add_one,add_assoc,add_comm 1]
    rfl
theorem revL_eq (l a : List ℕ) : revL l a = l.reverse++a := by
  induction l generalizing a with
  | nil => rfl
  | cons h t ih =>
    refine (ih (h::a)).trans ?_
    simp
theorem table_eq : table = (List.range 2350).map fun j => vs 52 (tau j) := by
  have h := tabR_eq 2350 0 []
  refine (revL_eq _ _).trans ?_
  rw [List.append_nil]
  refine (congrArg List.reverse h).trans ?_
  rw [List.append_nil,List.reverse_reverse]
  refine List.map_congr_left fun j hj => ?_
  rw [zero_add]
  exact vs_congr fun r _ => (if_pos (List.mem_range.mp hj)).symm
theorem getD_map (n : ℕ) (f : ℕ → ℕ) (k : ℕ) : ((List.range n).map f).getD k 0 = if k < n then f k else 0 := by
  split
  · next h => rw [List.getD_eq_getElem _ _ (by simpa using h)];simp
  · next h => rw [List.getD_eq_default _ _ (by simpa using h)]
theorem table_get (j : ℕ) : table.getD j 0 = vs 52 (tau j) := by
  rw [table_eq,getD_map]
  split
  · rfl
  · next h =>
    refine ((vs_congr fun r _ => ?_).trans (vs_zero 52)).symm
    exact if_neg h
theorem dropL_eq (l : List ℕ) (n : ℕ) : dropL l n = l.drop n := by
  induction l generalizing n with
  | nil => simp [dropL]
  | cons a t ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n
theorem getD_drop (l : List ℕ) (n k : ℕ) : (l.drop n).getD k 0 = l.getD (n+k) 0 := by
  simp [List.getD_eq_getElem?_getD]
/-! ### Receiver -/
/-- packed contribution of a cell at the table entry `j` -/
noncomputable def con (T : List ℕ) (M j : ℕ) : ℕ := Nat.land (Nat.mul (T.getD j 0) M) mD
theorem con_zero (T : List ℕ) (M j : ℕ) (h : T.length ≤ j) : con T M j = 0 := by
  rw [con,List.getD_eq_default _ _ h]
  change (0*M)&&&mD = 0
  rw [zero_mul,Nat.zero_and]
noncomputable def aV : Act → ℕ → ℕ | .nil,_ => 0 | .cons M p r,q => con p M q+aV r q
theorem step_eq (a : Act) : ∃ a', (∀ q, aV a' q = aV a (q+1)) ∧ ∀ s k, step a s k = k (s+aV a 0) a' := by
  induction a with
  | nil => exact ⟨.nil,fun _ => rfl,fun _ _ => rfl⟩
  | cons M p r ih =>
    obtain ⟨a',h1,h2⟩ := ih
    cases p with
    | nil =>
      refine ⟨a',fun q => ?_,fun s k => ?_⟩
      · rw [h1,aV,con_zero _ _ _ (Nat.zero_le _),zero_add]
      · rw [aV,con_zero _ _ _ (Nat.zero_le _),zero_add]
        exact h2 s k
    | cons t p =>
      refine ⟨.cons M p a',fun q => ?_,fun s k => ?_⟩
      · rw [aV,aV,h1]
        rfl
      · refine (h2 _ _).trans ?_
        rw [aV,←add_assoc]
        rfl
theorem pass1_succ (n : ℕ) (a : Act) (acc : List ℕ) : pass1 (n+1) a acc = step a (nat_lit 0) fun s a => pass1 n a (List.cons s acc) := rfl
theorem pass1_eq (n : ℕ) (a : Act) (acc : List ℕ) : pass1 n a acc = ((List.range n).map (aV a)).reverse++acc := by
  induction n generalizing a acc with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a',h1,h2⟩ := step_eq a
    rw [pass1_succ,h2,ih a']
    change _++(0+aV a 0)::acc = _
    rw [List.range_succ_eq_map,List.map_cons,List.reverse_cons,List.append_assoc,List.map_map,zero_add]
    have : (List.range n).map (aV a') = (List.range n).map (aV a ∘ Nat.succ) := List.map_congr_left fun q _ => h1 q
    rw [this]
    rfl
theorem pass2_cons (s : ℕ) (l : List ℕ) (a : Act) (acc : List ℕ) : pass2 (s::l) a acc =
    step a s fun s a => seqN (sq2 (quo s)) fun q => pass2 l a (List.cons q acc) := rfl
theorem pass2_eq (n : ℕ) (f : ℕ → ℕ) (a : Act) (acc : List ℕ) : pass2 ((List.range n).map f) a acc =
    ((List.range n).map fun p => sq2 (quo (f p+aV a p))).reverse++acc := by
  induction n generalizing f a acc with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a',h1,h2⟩ := step_eq a
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    rw [pass2_cons,h2,seqN_eq,ih (f ∘ Nat.succ) a',List.map_cons,List.reverse_cons,List.append_assoc,List.map_map]
    simp only [h1,Function.comp_def,Nat.succ_eq_add_one,List.singleton_append]
theorem rev_range (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).reverse = (List.range n).map fun p => f (n-1-p) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp
structure CR where
  kl : ℕ
  kr : ℕ
  ML : ℕ
  MR : ℕ
  p : Pts
noncomputable def ofL : List CR → Cels | [] => .nil | c::l => .cons c.kl c.kr c.ML c.MR c.p (ofL l)
/-- packed sums at the lattice point `k` -/
noncomputable def cS (T : List ℕ) (c : CR) (k : ℕ) : ℕ := if c.kl ≤ k then con T c.ML (k-c.kl) else con T c.MR (c.kr-k)
theorem con_drop (T : List ℕ) (M n q : ℕ) : con (T.drop n) M q = con T M (n+q) := by rw [con,con,getD_drop]
theorem actR_eq (T : List ℕ) (lo q : ℕ) (l : List CR) (h : ∀ c ∈ l, c.kl ≤ lo) :
    aV (actR T lo (ofL l)) q = (l.map fun c => cS T c (lo+q)).sum := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    change con (dropL T (lo-c.kl)) c.ML q+aV (actR T lo (ofL l)) q = _
    have hc := h c (List.mem_cons_self ..)
    rw [ih fun c hc => h c (List.mem_cons_of_mem _ hc),dropL_eq,con_drop,List.map_cons,List.sum_cons,cS,if_pos (by omega)]
    congr 2
    omega
theorem actL_eq (T : List ℕ) (hi q : ℕ) (hq : q ≤ hi) (l : List CR) (h : ∀ c ∈ l, hi < c.kl ∧ c.kl ≤ c.kr) :
    aV (actL T hi (ofL l)) q = (l.map fun c => cS T c (hi-q)).sum := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    change con (dropL T (c.kr-hi)) c.MR q+aV (actL T hi (ofL l)) q = _
    have hc := h c (List.mem_cons_self ..)
    rw [ih fun c hc => h c (List.mem_cons_of_mem _ hc),dropL_eq,con_drop,List.map_cons,List.sum_cons,cS,if_neg (by omega)]
    congr 2
    omega
noncomputable def qL (T : List ℕ) (L : List CR) (k : ℕ) : ℕ := sq2 (quo ((L.map fun c => cS T c k).sum))
theorem seg_eq (T : List ℕ) (lo n : ℕ) (cl cr L : List CR) (hL : (cl++cr).Perm L) (h1 : ∀ c ∈ cl, c.kl ≤ lo)
    (h2 : ∀ c ∈ cr, lo+n ≤ c.kl ∧ c.kl ≤ c.kr) : seg T lo n (ofL cl) (ofL cr) = ((List.range n).map fun p => qL T L (lo+p)).reverse := by
  have hs : seg T lo n (ofL cl) (ofL cr) = pass2 (pass1 n (actL T (Nat.pred (Nat.add lo n)) (ofL cr)) List.nil) (actR T lo (ofL cl)) List.nil := by
    with_unfolding_all rfl
  rw [hs,pass1_eq,List.append_nil,rev_range,pass2_eq,List.append_nil]
  refine congrArg List.reverse (List.map_congr_left fun p hp => ?_)
  have hp := List.mem_range.mp hp
  have hh : Nat.pred (Nat.add lo n) = lo+n-1 := rfl
  rw [hh,actR_eq T lo p cl h1,actL_eq T _ _ (by omega) cr fun c hc => ⟨by have := (h2 c hc).1;omega,(h2 c hc).2⟩,
    show lo+n-1-(n-1-p) = lo+p by omega,qL,←(hL.map fun c => cS T c (lo+p)).sum_eq,List.map_append,List.sum_append,add_comm]

/-! ### Rows -/
theorem tabS_eq (T : List ℕ) (n : ℕ) : tabS T n = (T.take n).map (fl mT 116) := by
  induction T generalizing n with
  | nil => simp [tabS]
  | cons t T ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change seqN (fl mT 116 t) (fun t => t::tabS T n) = _
      rw [seqN_eq,ih n]
      rfl
theorem zA_eq (z : List ℕ → ℕ) (hz : z [] = 0) (T H : List ℕ) :
    zA z T H = (∑ i ∈ range H.length, T.getD i 0*H.getD i 0)+z (T.drop H.length) := by
  induction T generalizing H with
  | nil => simp [zA,hz]
  | cons t T ih =>
    cases H with
    | nil => simp [zA]
    | cons q H =>
      refine (congrArg (Nat.add · _) (ih H)).trans ?_
      rw [List.length_cons,sum_range_succ']
      simp only [List.getD_cons_succ,List.getD_cons_zero,List.drop_succ_cons]
      change _+t*q = _
      ring
theorem zB_eq (z : List ℕ → ℕ → ℕ) (hz : ∀ j, z [] j = 0) (T H : List ℕ) (j : ℕ) :
    zB z T H j = (∑ i ∈ range H.length, T.getD i 0*H.getD i 0*(j+i))+z (T.drop H.length) (j+H.length) := by
  induction T generalizing H j with
  | nil => simp [zB,hz]
  | cons t T ih =>
    cases H with
    | nil => simp [zB]
    | cons q H =>
      refine (congrArg (Nat.add · _) (ih H (j+1))).trans ?_
      rw [List.length_cons,sum_range_succ']
      simp only [List.getD_cons_succ,List.getD_cons_zero,List.drop_succ_cons]
      change _+t*q*j = _
      simp only [add_zero,add_assoc,add_comm 1]
      ring
theorem sumL_eq (T : List ℕ) : sumL T = ∑ i ∈ range T.length, T.getD i 0 := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [List.getD_cons_succ,List.getD_cons_zero]
    rw [←ih]
    rfl
theorem zC_eq (T : List ℕ) (j : ℕ) : zC T j = ∑ i ∈ range T.length, T.getD i 0*(j+i) := by
  induction T generalizing j with
  | nil => rfl
  | cons t T ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [List.getD_cons_succ,List.getD_cons_zero]
    refine (congrArg (Nat.add · _) (ih (j+1))).trans ?_
    change _+t*j = _
    simp only [add_zero,add_assoc,add_comm 1]
/-- both windows in one sum -/
theorem two_windows (w : ℕ → ℕ) (n1 n2 : ℕ) (f g : ℕ → ℕ) (hw : ∀ i, n1+n2 ≤ i → w i = 0) (N : ℕ) (q : ℕ → ℕ)
    (hf : ∀ i < n1, f i = q i) (hg : ∀ i < n2, g i = q (n1+i)) (hN : ∀ i, N ≤ i → w i = 0) :
    (∑ i ∈ range n1, w i*f i)+(∑ i ∈ range n2, w (n1+i)*g i) = ∑ i ∈ range N, w i*q i := by
  have h1 : (∑ i ∈ range n1, w i*f i)+(∑ i ∈ range n2, w (n1+i)*g i) = ∑ i ∈ range (n1+n2), w i*q i := by
    rw [sum_range_add]
    congr 1
    · exact sum_congr rfl fun i hi => by rw [hf i (mem_range.mp hi)]
    · exact sum_congr rfl fun i hi => by rw [hg i (mem_range.mp hi)]
  rw [h1]
  rcases le_total (n1+n2) N with h|h
  · refine sum_subset (range_subset_range.mpr h) fun i _ hi => ?_
    rw [hw i (by simpa using hi),zero_mul]
  · refine (sum_subset (range_subset_range.mpr h) fun i _ hi => ?_).symm
    rw [hN i (by simpa using hi),zero_mul]
end Bp

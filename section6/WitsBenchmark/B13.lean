/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.B11
public import WitsBenchmark.B12

@[expose] public section

/-! Lane B, part 13: **the sums of a segment**. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan
open Finset Polynomial
open Pan (pf Gd Pd Cd Sg Bk K4 St Dif tab Pol Has tpK tnK npK nnK)
attribute [local irreducible] Pan.pf
namespace B
variable {m : ℕ} {D : Desc m} {t : ℕ → ℕ → ℕ} {P : Fin (m+1) → ℕ → ℤ[X]}

theorem Tk_in {j k : ℕ} {v : ℝ} {i : Fin (m+1)} (h : j ≤ i.val+2 ∧ i.val ≤ j+1) (q : ℕ) : Tk D t P j k v i q = Pan.Tc t (P i) (D.C i) k q v/2^208 := by
  unfold Tk
  by_cases hx : xx D k i ≤ 1600
  · rw [if_pos ⟨h,hx⟩]
  · rw [if_neg fun h => hx h.2,Pan.Tc,if_neg (show ¬Pan.dis (D.C i) k ≤ 1600 from hx),zero_div]
theorem Tk_out {j k : ℕ} {v : ℝ} {i : Fin (m+1)} (h : ¬(j ≤ i.val+2 ∧ i.val ≤ j+1)) (q : ℕ) : Tk D t P j k v i q = 0 := by
  unfold Tk; exact if_neg fun h' => h h'.1

/-- the exponent of a block fits the cell with the number `a-2` -/
def Hm (D : Desc m) (a hm : ℕ) : Prop := ∀ i : Fin (m+1), i.val+2 = a → D.sh i ≤ hm ∧ hm ≤ D.sh i+40
def UT (D : Desc m) (t : ℕ → ℕ → ℕ) (P : Fin (m+1) → ℕ → ℤ[X]) (j a hm k : ℕ) (v : ℝ) : ℝ :=
  ∑ i : Fin (m+1), if i.val+2 = a then 2^hm/2^(D.sh i)*Tk D t P j k v i 0 else 0
def UN (D : Desc m) (t : ℕ → ℕ → ℕ) (P : Fin (m+1) → ℕ → ℤ[X]) (j a hm k : ℕ) (v : ℝ) : ℝ :=
  ∑ i : Fin (m+1), if i.val+2 = a then 2^hm/2^(D.sh i)*(4*D.C i*Tk D t P j k v i 0+135*Tk D t P j k v i 1) else 0
theorem four {j : ℕ} {f : Fin (m+1) → ℝ} (h : ∀ i : Fin (m+1), ¬(j ≤ i.val+2 ∧ i.val ≤ j+1) → f i = 0) :
    ∑ i, f i = (∑ i : Fin (m+1), if i.val+2 = j then f i else 0)+(∑ i : Fin (m+1), if i.val+2 = j+1 then f i else 0)+
      (∑ i : Fin (m+1), if i.val+2 = j+2 then f i else 0)+∑ i : Fin (m+1), if i.val+2 = j+3 then f i else 0 := by
  rw [←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : j ≤ i.val+2 ∧ i.val ≤ j+1
  · obtain e | e | e | e : i.val+2 = j ∨ i.val+2 = j+1 ∨ i.val+2 = j+2 ∨ i.val+2 = j+3 := by omega
    · rw [if_pos e,if_neg (by omega),if_neg (by omega),if_neg (by omega)]; ring
    · rw [if_neg (by omega),if_pos e,if_neg (by omega),if_neg (by omega)]; ring
    · rw [if_neg (by omega),if_neg (by omega),if_pos e,if_neg (by omega)]; ring
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos e]; ring
  · rw [h i hi]; simp
theorem Ts_four (hm j k : ℕ) (v : ℝ) : Ts D t P hm j k v = UT D t P j j hm k v+UT D t P j (j+1) hm k v+UT D t P j (j+2) hm k v+UT D t P j (j+3) hm k v :=
  four fun i hi => by rw [Tk_out hi,mul_zero]
theorem Ns_four (hm j k : ℕ) (v : ℝ) : Ns D t P hm j k v = UN D t P j j hm k v+UN D t P j (j+1) hm k v+UN D t P j (j+2) hm k v+UN D t P j (j+3) hm k v :=
  four fun i hi => by rw [Tk_out hi,Tk_out hi]; ring
theorem one {i : Fin (m+1)} (f : Fin (m+1) → ℝ) : (∑ i' : Fin (m+1), if i'.val+2 = i.val+2 then f i' else 0) = f i := by
  rw [sum_eq_single i]
  · rw [if_pos rfl]
  · intro b _ hb; exact if_neg fun e => hb (Fin.ext (by omega))
  · intro h; exact absurd (mem_univ _) h
theorem none {a : ℕ} (h : ∀ i : Fin (m+1), i.val+2 ≠ a) (f : Fin (m+1) → ℝ) : (∑ i' : Fin (m+1), if i'.val+2 = a then f i' else 0) = 0 :=
  sum_eq_zero fun i _ => if_neg (h i)

/-- what is handed over for the cell with the number `a-2` -/
structure Cl (D : Desc m) (t : ℕ → ℕ → ℕ) (P : Fin (m+1) → ℕ → ℤ[X]) (idx : ℕ → ℕ → ℕ → ℕ) (j a c s : ℕ) (L : List K4) (α β : ℕ → ℕ → ℤ) : Prop where
  da : Dif L tpK tnK α
  db : Dif L npK nnK β
  size : ∀ hm, Hm D a hm → ∀ k < 24, ∀ l < 1601, |2^(hm-s)*α k l| ≤ (2^252:ℤ) ∧ |2^(hm-s)*β k l| ≤ (2^252:ℤ)
  val : ∀ hm, Hm D a hm → ∀ (k0 n : ℕ) (v : ℝ), D.K j ≤ k0 → k0+n < D.K (j+1) →
    2^(hm-s)*(∑ k ∈ Finset.range 24, (Pan.ext (α k) (idx c k0 n):ℝ)*v^k)/2^208 = UT D t P j a hm (k0+n) v ∧
    2^(hm-s)*(∑ k ∈ Finset.range 24, (Pan.ext (β k) (idx c k0 n):ℝ)*v^k)/2^208 = UN D t P j a hm (k0+n) v
theorem cl_none (idx : ℕ → ℕ → ℕ → ℕ) (j : ℕ) {a : ℕ} (h : ∀ i : Fin (m+1), i.val+2 ≠ a) : Cl D t P idx j a 0 0 [] (fun _ _ => 0) (fun _ _ => 0) where
  da := Or.inl ⟨rfl,fun _ _ => rfl⟩
  db := Or.inl ⟨rfl,fun _ _ => rfl⟩
  size _ _ _ _ _ _ := by simp
  val hm _ k0 n v _ _ := by rw [UT,UN,none h,none h]; simp [Pan.ext]

/-- the literals of the moments as polynomials with small digits -/
structure Pa (D : Desc m) (As : List (List ℕ)) (P : Fin (m+1) → ℕ → ℤ[X]) : Prop where
  len : ∀ i : Fin (m+1), (As.getD i.val []).length = 21
  pol : ∀ i, ∀ n < 21, Pol ((As.getD i.val []).getD n 0) (P i n)
  small : ∀ i, ∀ n < 21, ∀ k, |(P i n).coeff k| ≤ 2^92
  mom : ∀ i, ∀ n ≤ 20, ∀ v : ℝ, |v| ≤ 1 → |D.amp i n v-aeval v (P i n)/2^104| ≤ momErr n

theorem cd_get {g : Gd} {p : Pd} (hF : Fits D g p) : p.cd.length = m+1 ∧ ∀ i : Fin (m+1), ∃ d, p.cd[i.val]? = some d ∧ d.c = D.C i ∧ d.sh = D.sh i := by
  have h := hF.cd
  have hl : p.cd.length = m+1 := by rw [h.length_eq,List.length_finRange]
  refine ⟨hl,fun i => ?_⟩
  have := (List.forall₂_iff_get.mp h).2 i.val (by rw [hl]; exact i.isLt) (by rw [List.length_finRange]; exact i.isLt)
  refine ⟨p.cd.get ⟨i.val,by rw [hl]; exact i.isLt⟩,by simp,?_,?_⟩
  · simpa using this.1
  · simpa using this.2.1

theorem pow_two_sub {hm s : ℕ} (h : s ≤ hm) : (2:ℝ)^(hm-s) = 2^hm/2^s := by
  rw [eq_div_iff (by positivity),←pow_add,Nat.sub_add_cancel h]
theorem C_le {g : Gd} {p : Pd} (hF : Fits D g p) (hT : Tame D) (i : Fin (m+1)) : D.C i ≤ 14200 := by
  have h₁ := hF.right
  have h₂ := mono' hT (a:=i.val) (b:=m) (by have := i.isLt; omega) le_rfl
  have h₃ : D.c i.val = D.C i := c_eq i
  omega
section
variable {g : Gd} {p : Pd} {As : List (List ℕ)} {rows Hs Hr : List ℕ} (hF : Fits D g p) (hT : Tame D) (ht : TableOk rows) (hc : ColsOk rows Hs Hr)
  (hP : Pa D As P) {j : ℕ} (hj : j ≤ m+1)
include hF hT ht hc hP hj

theorem right_cl {a : ℕ} (ha : a ≤ j+1) (haj : j ≤ a) : ∃ c s L α β, (∀ k, Pan.cellD true Hs p.cd As a k = k c s L) ∧ Cl D (tdig rows) P (fun c k0 n => k0-c+n) j a c s L α β := by
  by_cases h₀ : a < 2
  · exact ⟨0,0,[],_,_,fun k => Pan.cellD_low h₀ k,cl_none _ _ fun i => by omega⟩
  obtain ⟨n,rfl⟩ : ∃ n, a = n+2 := ⟨a-2,by omega⟩
  obtain ⟨hl,hd⟩ := cd_get hF
  have hn : n < m+1 := by omega
  set i : Fin (m+1) := ⟨n,hn⟩ with hi
  have hin : i.val = n := rfl
  obtain ⟨d,d₁,d₂,d₃⟩ := hd i
  have hC := C_le hF hT i
  obtain ⟨L,l₁,l₂⟩ := right_cell ht hc (As:=As) d₁ (hP.len i) (hP.pol i) (hP.small i) (by rw [d₂]; exact hC)
  refine ⟨_,_,L,_,_,l₁,l₂.a,l₂.b,fun hm h => l₂.size hm (by rw [d₃]; exact (h i rfl).2),fun hm h k0 r v h₁ h₂ => ?_⟩
  have hck : d.c ≤ k0 := by
    have e : D.c n = D.C i := c_eq i
    have := mono' hT (a:=n) (b:=j-1) (by omega) (by omega)
    rw [K_mid (by omega) hj] at h₁
    omega
  have w := Pan.right_val (t:=tdig rows) (P:=P i) (fun n hn => (hP.pol i n hn).deg) hck r v
  have e₁ : ∀ f : Fin (m+1) → ℝ, (∑ i' : Fin (m+1), if i'.val+2 = n+2 then f i' else 0) = f i := fun f => one (i:=i) f
  rw [w.1,w.2,UT,UN,e₁,e₁,Tk_in ⟨by omega,by omega⟩,Tk_in ⟨by omega,by omega⟩,d₂,d₃,pow_two_sub (h i rfl).1]
  constructor <;> ring
theorem left_cl {a : ℕ} (ha : a ≤ j+3) (haj : j+2 ≤ a) : ∃ c s L α β, (∀ k, Pan.cellD false Hr p.cd As a k = k c s L) ∧ Cl D (tdig rows) P Pan.idL j a c s L α β := by
  obtain ⟨n,rfl⟩ : ∃ n, a = n+2 := ⟨a-2,by omega⟩
  obtain ⟨hl,hd⟩ := cd_get hF
  by_cases hn : m+1 ≤ n
  · exact ⟨0,0,[],_,_,fun k => Pan.cellD_high (by rw [hl]; exact hn) k,cl_none _ _ fun i => by have := i.isLt; omega⟩
  have hn : n < m+1 := by omega
  set i : Fin (m+1) := ⟨n,hn⟩ with hi
  have hin : i.val = n := rfl
  obtain ⟨d,d₁,d₂,d₃⟩ := hd i
  have hC := C_le hF hT i
  obtain ⟨L,l₁,l₂⟩ := left_cell ht hc (As:=As) d₁ (hP.len i) (hP.pol i) (hP.small i) (by rw [d₂]; exact hC)
  refine ⟨_,_,L,_,_,l₁,l₂.a,l₂.b,fun hm h => l₂.size hm (by rw [d₃]; exact (h i rfl).2),fun hm h k0 r v h₁ h₂ => ?_⟩
  have hck : k0+r < d.c := by
    have e : D.c n = D.C i := c_eq i
    have := mono' hT (a:=j) (b:=n) (by omega) (by omega)
    rw [K_mid (by omega) (by omega),Nat.add_sub_cancel] at h₂
    omega
  have w := Pan.left_val (t:=tdig rows) (P:=P i) (fun n hn => (hP.pol i n hn).deg) hck v
  have e₁ : ∀ f : Fin (m+1) → ℝ, (∑ i' : Fin (m+1), if i'.val+2 = n+2 then f i' else 0) = f i := fun f => one (i:=i) f
  rw [w.1,w.2,UT,UN,e₁,e₁,Tk_in ⟨by omega,by omega⟩,Tk_in ⟨by omega,by omega⟩,d₂,d₃,pow_two_sub (h i rfl).1]
  constructor <;> ring
end

/-- one block: the packed numbers hold the sums over all cells -/
theorem block {j : ℕ} {c₁ s₁ c₂ s₂ c₃ s₃ c₄ s₄ : ℕ} {L₁ L₂ L₃ L₄ : List K4} {α₁ β₁ α₂ β₂ α₃ β₃ α₄ β₄ : ℕ → ℕ → ℤ}
    (h₁ : Cl D t P (fun c k0 n => k0-c+n) j j c₁ s₁ L₁ α₁ β₁) (h₂ : Cl D t P (fun c k0 n => k0-c+n) j (j+1) c₂ s₂ L₂ α₂ β₂)
    (h₃ : Cl D t P Pan.idL j (j+2) c₃ s₃ L₃ α₃ β₃) (h₄ : Cl D t P Pan.idL j (j+3) c₄ s₄ L₄ α₄ β₄) (d : ℕ) (x : Bk)
    (hm : ∀ a, j ≤ a → a ≤ j+3 → Hm D a x.hm) (hn : x.n ≤ 2^d) (hx : x.n = 0 ∨ D.K j ≤ x.k0 ∧ x.k0+x.n ≤ D.K (j+1)) :
    ∃ a b, a < 2^(6144*2^d) ∧ b < 2^(6144*2^d) ∧ (∀ n < x.n, ∃ T N : ℤ[X], Wide (slot a n) T ∧ Wide (slot b n) N ∧ ∀ v : ℝ,
        aeval v T/2^208 = Ts D t P x.hm j (x.k0+n) v ∧ aeval v N/2^208 = Ns D t P x.hm j (x.k0+n) v) ∧
      ∀ st, Pan.blockD d x c₁ s₁ L₁ c₂ s₂ L₂ c₃ s₃ L₃ c₄ s₄ L₄ st = Pan.walk x.hm x.t0 d x.n (Nat.shiftLeft 6144 d) a b 0 0 st := by
  obtain ⟨k0,n,hh,t0⟩ := x
  (try dsimp only at hm hn hx ⊢)
  have m₁ := hm j le_rfl (by omega)
  have m₂ := hm (j+1) (by omega) (by omega)
  have m₃ := hm (j+2) (by omega) (by omega)
  have m₄ := hm (j+3) (by omega) le_rfl
  have A := Pan.cols_ok (d:=d) (k0:=k0) (pc:=c₁) (qc:=c₂) (rc:=c₃) (sc:=c₄) h₁.da h₂.da h₃.da h₄.da (fun k hk l hl => (h₁.size _ m₁ k hk l hl).1) (fun k hk l hl => (h₂.size _ m₂ k hk l hl).1)
    (fun k hk l hl => (h₃.size _ m₃ k hk l hl).1) (fun k hk l hl => (h₄.size _ m₄ k hk l hl).1)
  have B := Pan.cols_ok (d:=d) (k0:=k0) (pc:=c₁) (qc:=c₂) (rc:=c₃) (sc:=c₄) h₁.db h₂.db h₃.db h₄.db (fun k hk l hl => (h₁.size _ m₁ k hk l hl).2) (fun k hk l hl => (h₂.size _ m₂ k hk l hl).2)
    (fun k hk l hl => (h₃.size _ m₃ k hk l hl).2) (fun k hk l hl => (h₄.size _ m₄ k hk l hl).2)
  have wA := block_wide A.1 A.2
  have wB := block_wide B.1 B.2
  refine ⟨_,_,wA.1,wB.1,fun r hr => ⟨_,_,wA.2 r (by omega),wB.2 r (by omega),fun v => ?_⟩,fun st => Pan.blockD_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
  have hx : D.K j ≤ k0 ∧ k0+n ≤ D.K (j+1) := hx.resolve_left (by omega)
  have v₁ := h₁.val _ m₁ k0 r v hx.1 (by omega)
  have v₂ := h₂.val _ m₂ k0 r v hx.1 (by omega)
  have v₃ := h₃.val _ m₃ k0 r v hx.1 (by omega)
  have v₄ := h₄.val _ m₄ k0 r v hx.1 (by omega)
  have key : ∀ α β γ δ : ℕ → ℕ → ℤ, ∑ k ∈ Finset.range 24, (Pan.dgs k0 hh c₁ s₁ c₂ s₂ c₃ s₃ c₄ s₄ α β γ δ k r:ℝ)*v^k/2^208 =
      2^(hh-s₁)*(∑ k ∈ Finset.range 24, (Pan.ext (α k) (k0-c₁+r):ℝ)*v^k)/2^208+2^(hh-s₂)*(∑ k ∈ Finset.range 24, (Pan.ext (β k) (k0-c₂+r):ℝ)*v^k)/2^208+
      2^(hh-s₃)*(∑ k ∈ Finset.range 24, (Pan.ext (γ k) (Pan.idL c₃ k0 r):ℝ)*v^k)/2^208+2^(hh-s₄)*(∑ k ∈ Finset.range 24, (Pan.ext (δ k) (Pan.idL c₄ k0 r):ℝ)*v^k)/2^208 := fun α β γ δ => by
    simp only [mul_sum,sum_div]
    rw [←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Pan.dgs]; push_cast; ring
  rw [aeval_dig,aeval_dig,sum_div,sum_div,key,key,Ts_four,Ns_four]
  exact ⟨by rw [v₁.1,v₂.1,v₃.1,v₄.1],by rw [v₁.2,v₂.2,v₃.2,v₄.2]⟩
end B

theorem B.pol_coeff {U : ℕ} {q : ℤ[X]} (h : Pol U q) {k : ℕ} (hk : k < 24) : ((U/2^(256*k)%2^256:ℕ):ℤ) = q.coeff k+2^124 := by
  have h₁ := (Pan.dg_eq h hk).1
  have h₂ : Pan.dg U (256*k) = U/2^(256*k)%2^256 := by
    show (U>>>(256*k))&&&(2^256-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  rwa [h₂] at h₁
theorem sum_layer : SumLayer := by
  intro m D g p As rows Hs Hr j s hG hF ht hc hM hS hT hSm hj hs hR
  classical
  -- the polynomials of the moments
  have ex : ∀ (i : Fin (m+1)) (n : ℕ), ∃ q : ℤ[X], n < 21 → Pol ((As.getD i.val []).getD n 0) q ∧
      ∀ v : ℝ, |v| ≤ 1 → |D.amp i n v-aeval v q/2^104| ≤ momErr n := fun i n => by
    by_cases hn : n < 21
    · obtain ⟨q,h₁,h₂⟩ := (hM.2 i).2 n (by omega); exact ⟨q,fun _ => ⟨h₁,h₂⟩⟩
    · exact ⟨0,fun h => absurd h hn⟩
  choose P hP using ex
  have hPa : B.Pa D As P := {
    len := fun i => (hM.2 i).1
    pol := fun i n hn => (hP i n hn).1
    small := fun i n hn k => by
      rcases Nat.lt_or_ge k 24 with hk | hk
      · have := hSm i.val i.isLt n hn k hk
        rwa [B.pol_coeff (hP i n hn).1 hk,add_sub_cancel_right] at this
      · rw [(hP i n hn).1.deg k hk]; norm_num
    mom := fun i n hn v hv => (hP i n (by omega)).2 v hv }
  have hL : B.Lit D (tdig rows) P := ⟨fun l hl => B.t_row ht hl,hPa.mom⟩
  obtain ⟨c₁,s₁,L₁,α₁,β₁,e₁,h₁⟩ := B.right_cl hF hT ht hc hPa hj (a:=j) (by omega) le_rfl
  obtain ⟨c₂,s₂,L₂,α₂,β₂,e₂,h₂⟩ := B.right_cl hF hT ht hc hPa hj (a:=j+1) le_rfl (by omega)
  obtain ⟨c₃,s₃,L₃,α₃,β₃,e₃,h₃⟩ := B.left_cl hF hT ht hc hPa hj (a:=j+2) (by omega) le_rfl
  obtain ⟨c₄,s₄,L₄,α₄,β₄,e₄,h₄⟩ := B.left_cl hF hT ht hc hPa hj (a:=j+3) le_rfl (by omega)
  refine ⟨c₁,s₁,c₂,s₂,c₃,s₃,c₄,s₄,L₁,L₂,L₃,L₄,e₁,e₂,e₃,e₄,fun x hx => ?_⟩
  -- the numbers of points
  have num : s.b.n ≤ 2^(dep m j) ∧ s.b'.n ≤ 2^(dep m j) := by
    have := hs.stop; have := hs.start
    rcases Nat.eq_zero_or_pos j with j₀ | j₀
    · subst j₀
      have z := hs.ends (Or.inl rfl)
      rw [dep,if_pos (Or.inl rfl)]
      rw [B.K_zero] at *; rw [zero_add,B.K_mid le_rfl (by omega)] at *
      simp only [Nat.sub_self] at *
      omega
    rcases Nat.lt_or_ge m j with j₁ | j₁
    · have j₂ : j = m+1 := by omega
      subst j₂
      have z := hs.ends (Or.inr rfl)
      rw [dep,if_pos (Or.inr rfl)]
      rw [B.K_end] at *; rw [B.K_mid (by omega) le_rfl,Nat.add_sub_cancel] at *
      omega
    · have z := hs.half j₀ j₁
      have q := hT.gap (j-1) (by omega)
      rw [Nat.sub_add_cancel j₀] at q
      rw [dep,if_neg (by omega)]
      rw [B.K_mid j₀ (by omega)] at *; rw [B.K_mid (by omega) (by omega),Nat.add_sub_cancel] at *
      omega
  have sizes : ∀ y : Bk, y ∈ [s.b,s.b'] → (∀ l ≤ m, j ≤ l+2 → l ≤ j+1 → D.ex l ≤ y.hm ∧ y.hm ≤ D.ex l+40) ∧ y.n ≤ 2^(dep m j) ∧ (y.n = 0 ∨ D.K j ≤ y.k0 ∧ y.k0+y.n ≤ D.K (j+1)) := fun y hy => by
    have h₃ := hs.stop; have h₄ := hs.start; have h₅ := hs.mid
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with e | e
    · subst e; exact ⟨fun l a b c => ⟨(hs.top l a b c).1,(hR l a b c).1⟩,num.1,Or.inr (by omega)⟩
    · subst e; exact ⟨fun l a b c => ⟨(hs.top l a b c).2,(hR l a b c).2⟩,num.2,by omega⟩
  obtain ⟨z₁,z₂,z₃⟩ := sizes x hx
  obtain ⟨a,b,a₁,b₁,ab,st⟩ := B.block h₁ h₂ h₃ h₄ (dep m j) x (fun a ha hb i hi => by
    have := z₁ i.val (by have := i.isLt; omega) (by omega) (by omega)
    rwa [B.ex_eq] at this) z₂ z₃
  refine ⟨a,b,⟨z₂,a₁,b₁,fun n hn => ?_⟩,st⟩
  obtain ⟨T,N,w₁,w₂,w₃⟩ := ab n hn
  have z₃ := z₃.resolve_left (by omega)
  refine ⟨T,N,w₁,w₂,fun v hv => ?_⟩
  have hA := at_of hG hv
  rw [(w₃ v).1,(w₃ v).2]
  exact ⟨B.mass_le hS hL hT hj (by omega) (by omega) hv hA,fun i z hz => B.equation hS hL hT hj (by omega) (by omega) hv hA i hz⟩
end PanPlan
end

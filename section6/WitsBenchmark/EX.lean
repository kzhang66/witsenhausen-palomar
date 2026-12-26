/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EW

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
/-! Endpoint matrix, part 13: a whole block of nodes. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
open B3
noncomputable section
theorem phT_lt (T n : ℕ) : phT T n < 2^101 := by
  have h : phT T n = (T >>> (101*n)) &&& (2^101-1) := by unfold phT; norm_num; (try rfl)
  rw [h,Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by norm_num)
variable {Cc σ eL eR s : ℝ} {w : ℕ} {kn ke : ℝ → Fin 6 → ℝ} {ks : ℝ → ℝ} {a b : ℕ → ℝ}
theorem Lnode_congr (hw : w ≤ 1) (h : ∀ j < 432, a j = b j) {i : ℕ} (hi : i < 6) (s d : ℝ) : Lnode a w i s d = Lnode b w i s d := by
  unfold Lnode; congr 2
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.mp hk
  unfold fd vd
  rw [h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega)]
theorem Ledge_congr (hw : w ≤ 1) (h : ∀ j < 432, a j = b j) {i : ℕ} (hi : i < 6) (s d : ℝ) : Ledge a w i s d = Ledge b w i s d := by
  unfold Ledge; congr 2
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.mp hk
  unfold fd vd
  rw [h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega)]
theorem DigOK.congr (h' : DigOK Cc σ eL eR s w kn ke ks a) (hw : w ≤ 1) (h : ∀ j < 432, a j = b j) : DigOK Cc σ eL eR s w kn ke ks b := by
  refine ⟨fun i t d' h₁ h₂ => ?_,fun i t h₁ => ?_,fun i t h₁ => ?_,fun t h₁ => ?_,fun t h₁ => ?_⟩
  · rw [← Lnode_congr hw h i.2,← h _ (by omega)]; exact h'.node i t d' h₁ h₂
  · rw [← Ledge_congr hw h i.2,← h _ (by omega)]; exact h'.left i t h₁
  · rw [← Ledge_congr hw h i.2,← h _ (by omega)]; exact h'.right i t h₁
  · rw [← h _ (by omega),← h _ (by omega),← h _ (by omega)]; exact h'.sleft t h₁
  · rw [← h _ (by omega),← h _ (by omega),← h _ (by omega)]; exact h'.sright t h₁
theorem DigOK.fcongr {kn' ke' : ℝ → Fin 6 → ℝ} {ks' : ℝ → ℝ} (h' : DigOK Cc σ eL eR s w kn ke ks a) (h₁ : ∀ t i, kn t i = kn' t i) (h₂ : ∀ t i, ke t i = ke' t i)
    (h₃ : ∀ t, ks t = ks' t) : DigOK Cc σ eL eR s w kn' ke' ks' a := by
  rw [show kn' = kn from funext fun t => funext fun i => (h₁ t i).symm,show ke' = ke from funext fun t => funext fun i => (h₂ t i).symm,
    show ks' = ks from funext fun t => (h₃ t).symm]; exact h'
/-- summation of packed nodes -/
theorem run_sum {f : ℕ → ℕ} {a : ℕ → ℕ → ℕ} {z : ℕ → ℕ} : ∀ N, (∀ n < N, f n = ∑ j ∈ range 432, a n j*X^j+z n*X^432) →
    runN f N = ∑ j ∈ range 432, (∑ n ∈ range N, a n j)*X^j+(∑ n ∈ range N, z n)*X^432
  | 0,_ => by simp [runN]
  | N+1,h => by
    have e : runN f (N+1) = runN f N+f N := rfl
    rw [e,run_sum N fun n hn => h n (by omega),h N (by omega),sum_range_succ (fun n => z n),add_mul]
    have : ∑ j ∈ range 432, (∑ n ∈ range (N+1), a n j)*X^j = ∑ j ∈ range 432, (∑ n ∈ range N, a n j)*X^j+∑ j ∈ range 432, a N j*X^j := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by rw [sum_range_succ,add_mul]
    rw [this]; ring
/-- what a node, and a block, says -/
theorem block_digits {f : ℕ → ℕ} {N K : ℕ} {P : ℕ → (ℕ → ℕ) → Prop} (hN : N ≤ 1101)
    (h : ∀ n < N, ∃ a : ℕ → ℕ, ∃ z, f n = ∑ j ∈ range 432, a j*X^j+z*X^432 ∧ (z = 0 → (∀ j, a j < 2^225) ∧ P n a))
    (hK : runN f N = K) (hlt : K < X^432) : ∃ a : ℕ → ℕ → ℕ, (∀ n < N, P n (a n)) ∧ ∀ j < 432, dig K j = ∑ n ∈ range N, a n j := by
  choose a z h₁ h₂ using h
  let a' : ℕ → ℕ → ℕ := fun n => if hn : n < N then a n hn else 0
  let z' : ℕ → ℕ := fun n => if hn : n < N then z n hn else 0
  have ea (n) (hn : n < N) : a' n = a n hn := dif_pos hn
  have ez (n) (hn : n < N) : z' n = z n hn := dif_pos hn
  have hs := run_sum (f:=f) (a:=a') (z:=z') N fun n hn => by rw [ea n hn,ez n hn]; exact h₁ n hn
  rw [hK] at hs
  have hz := top_sum (fun j => ∑ n ∈ range N, a' n j) (∑ n ∈ range N, z' n) 432 (by rw [← hs]; exact hlt)
  have hz' (n) (hn : n < N) : z n hn = 0 := by rw [← ez n hn]; exact (sum_eq_zero_iff.mp hz) n (mem_range.mpr hn)
  refine ⟨a',fun n hn => by rw [ea n hn]; exact (h₂ n hn (hz' n hn)).2,fun j hj => ?_⟩
  rw [dig_eq,hs]
  refine dig_sum (by norm_num [X]) (fun j => ∑ n ∈ range N, a' n j) _ 432 (fun j _ => ?_) j hj
  have : ∑ n ∈ range N, a' n j ≤ ∑ n ∈ range N, 2^225 := sum_le_sum fun n hn => by
    have hn := mem_range.mp hn
    rw [ea n hn]; exact ((h₂ n hn (hz' n hn)).1 j).le
  rw [sum_const,card_range,smul_eq_mul] at this
  refine this.trans_lt ?_
  calc N*2^225 ≤ 1101*2^225 := Nat.mul_le_mul_right _ hN
    _ < X := by norm_num [X]
/-- the three sums over the nodes `y n`, `n < N` -/
def sN (m u : Fin 13 → Fin 48 → ℝ) (y : ℕ → ℝ) (g : ℕ → Fin 6 → ℝ) (N : ℕ) (t : ℝ) (i : Fin 6) : ℝ := ∑ n ∈ range N, ker (y n) (Mu m u (y n)) t*g n i
def sE (m u : Fin 13 → Fin 48 → ℝ) (y : ℕ → ℝ) (g : ℕ → Fin 6 → ℝ) (N : ℕ) (t : ℝ) (i : Fin 6) : ℝ := ∑ n ∈ range N, edg (y n) (Mu m u (y n)) t*g n i
def sS (m u : Fin 13 → Fin 48 → ℝ) (y : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ := ∑ n ∈ range N, slo (y n) (Mu m u (y n)) t
variable {m u μ d : Fin 13 → Fin 48 → ℝ} {C M σ eL eR UL UR : Fin 13 → ℝ}
theorem block_two {w : WD} {l r : Fin 13} {sl sr : ℝ} {T N K n₀ g : ℕ} (h : Src m u μ d C M σ) (hw : PairOK μ d C M σ eL eR w l r sl sr)
    (hL : ∀ c, |UL c-C c-eL c| ≤ σ c) (hR : ∀ c, |UR c-C c-eR c| ≤ σ c) (hT : ∀ n ≤ 1100, PHok (phT T n) n) (hN : N ≤ 1101) (h₀ : n₀+N ≤ g+1) (hg : g ≤ 1100)
    (y : ℕ → ℝ) (hy : ∀ n < N, y n = C l+sl*((n₀+n:ℕ)/125) ∧ y n = C r+sr*((g-n₀-n:ℕ)/125))
    (hφ : ∀ n < N, Rest m u (y n) {l,r}*S ≤ w.eF) (hK : runN (fun i => nd T w (Nat.add n₀ i) (Nat.sub (g-n₀) i)) N = K) (hlt : K < X^432) :
    DigOK (C l) (σ l) (eL l) (eR l) sl 0 (sN m u y (fun n => f2 (fnc m u M UL UR (y n) l) (fnc m u M UL UR (y n) r)) N)
      (sE m u y (fun n => f2 (fnc m u M UL UR (y n) l) (fnc m u M UL UR (y n) r)) N) (sS m u y N) (fun j => (dig K j:ℝ)) ∧
    DigOK (C r) (σ r) (eL r) (eR r) sr 1 (sN m u y (fun n => f2 (fnc m u M UL UR (y n) l) (fnc m u M UL UR (y n) r)) N)
      (sE m u y (fun n => f2 (fnc m u M UL UR (y n) l) (fnc m u M UL UR (y n) r)) N) (sS m u y N) (fun j => (dig K j:ℝ)) := by
  let P (n : ℕ) (a : ℕ → ℕ) : Prop :=
    DigOK (C l) (σ l) (eL l) (eR l) sl 0 (fun t i => ker (y n) (Mu m u (y n)) t*f2 (fnc m u M UL UR (y n) l) (fnc m u M UL UR (y n) r) i)
      (fun t i => edg (y n) (Mu m u (y n)) t*f2 (fnc m u M UL UR (y n) l) (fnc m u M UL UR (y n) r) i) (fun t => slo (y n) (Mu m u (y n)) t) (fun j => (a j:ℝ)) ∧
    DigOK (C r) (σ r) (eL r) (eR r) sr 1 (fun t i => ker (y n) (Mu m u (y n)) t*f2 (fnc m u M UL UR (y n) l) (fnc m u M UL UR (y n) r) i)
      (fun t i => edg (y n) (Mu m u (y n)) t*f2 (fnc m u M UL UR (y n) l) (fnc m u M UL UR (y n) r) i) (fun t => slo (y n) (Mu m u (y n)) t) (fun j => (a j:ℝ))
  obtain ⟨a,ha,hd⟩ := block_digits (P:=P) hN (fun n hn => by
    have hy' := hy n hn
    refine nd_spec (Q:=fun v => ∃ a : ℕ → ℕ, ∃ z, v = ∑ j ∈ range 432, a j*X^j+z*X^432 ∧ (z = 0 → (∀ j, a j < 2^225) ∧ P n a))
      h hw hL hR (n:=Nat.add n₀ n) (n':=Nat.sub (g-n₀) n) (by simp only [Nat.add_eq]; omega) (by simp only [Nat.sub_eq]; omega) hy'.1 hy'.2
      (hT _ (by simp only [Nat.add_eq]; omega)) (hT _ (by simp only [Nat.sub_eq]; omega)) (hφ n hn) ?_
    intro F V W L K z hl₁ hl₂ H
    refine ⟨_,z,enc2_sum F V W L K _ _ _ _ z hl₁ hl₂,fun hz => ?_⟩
    obtain ⟨t₁,t₂,-,b₁,b₂,b₃,b₄,b₅⟩ := H hz (phT_lt _ _) (phT_lt _ _)
    exact ⟨ad_lt b₁ b₂ b₃ b₄ b₅ (phT_lt _ _) (phT_lt _ _) (by simp only [Nat.add_eq]; omega) (by simp only [Nat.sub_eq]; omega),
      dig_left t₁,dig_right t₂⟩) hK hlt
  have hc (j : ℕ) (hj : j < 432) : ∑ n ∈ range N, (a n j:ℝ) = (dig K j:ℝ) := by rw [hd j hj]; push_cast; rfl
  exact ⟨(DigOK.sum N fun n hn => (ha n hn).1).congr (by norm_num) hc,(DigOK.sum N fun n hn => (ha n hn).2).congr (by norm_num) hc⟩
/-- all nodes of a block respect the bounds of the functionals -/
theorem block_two_sup {w : WD} {l r : Fin 13} {sl sr : ℝ} {T N K n₀ g : ℕ} (h : Src m u μ d C M σ) (hw : PairOK μ d C M σ eL eR w l r sl sr)
    (hL : ∀ c, |UL c-C c-eL c| ≤ σ c) (hR : ∀ c, |UR c-C c-eR c| ≤ σ c) (hT : ∀ n ≤ 1100, PHok (phT T n) n) (hN : N ≤ 1101) (h₀ : n₀+N ≤ g+1) (hg : g ≤ 1100)
    (y : ℕ → ℝ) (hy : ∀ n < N, y n = C l+sl*((n₀+n:ℕ)/125) ∧ y n = C r+sr*((g-n₀-n:ℕ)/125))
    (hφ : ∀ n < N, Rest m u (y n) {l,r}*S ≤ w.eF) (hK : runN (fun i => nd T w (Nat.add n₀ i) (Nat.sub (g-n₀) i)) N = K) (hlt : K < X^432) :
    ∀ n < N, ∀ i, |f2 (fnc m u M UL UR (y n) l) (fnc m u M UL UR (y n) r) i| *S ≤ w.FM.getD i 0 := by
  obtain ⟨a,ha,-⟩ := block_digits (P:=fun n _ => ∀ i, |f2 (fnc m u M UL UR (y n) l) (fnc m u M UL UR (y n) r) i| *S ≤ w.FM.getD i 0) hN (fun n hn => by
    have hy' := hy n hn
    refine nd_spec (Q:=fun v => ∃ a : ℕ → ℕ, ∃ z, v = ∑ j ∈ range 432, a j*X^j+z*X^432 ∧ (z = 0 → (∀ j, a j < 2^225) ∧
        ∀ i, |f2 (fnc m u M UL UR (y n) l) (fnc m u M UL UR (y n) r) i| *S ≤ w.FM.getD i 0))
      h hw hL hR (n:=Nat.add n₀ n) (n':=Nat.sub (g-n₀) n) (by simp only [Nat.add_eq]; omega) (by simp only [Nat.sub_eq]; omega) hy'.1 hy'.2
      (hT _ (by simp only [Nat.add_eq]; omega)) (hT _ (by simp only [Nat.sub_eq]; omega)) (hφ n hn) ?_
    intro F V W L K z hl₁ hl₂ H
    refine ⟨_,z,enc2_sum F V W L K _ _ _ _ z hl₁ hl₂,fun hz => ?_⟩
    obtain ⟨-,-,t,b₁,b₂,b₃,b₄,b₅⟩ := H hz (phT_lt _ _) (phT_lt _ _)
    exact ⟨ad_lt b₁ b₂ b₃ b₄ b₅ (phT_lt _ _) (phT_lt _ _) (by simp only [Nat.add_eq]; omega) (by simp only [Nat.sub_eq]; omega),t⟩) hK hlt
  exact ha
theorem enc1_eq (F V : FV) (L : List ℕ) (p n z : ℕ) : Nat.add (Nat.mul (Nat.add (packL Y (cen F)) (Nat.mul (Nat.pow Y 12) (packL Y (cen V)))) (Nat.mul p (geo (Nat.mul n X))))
        (Nat.mul (Nat.pow Y 48) (Nat.add (packL X L) (Nat.mul (Nat.pow X 48) z))) =
    enc2 F V V L (List.replicate 24 0) p 0 n 0 z := by
  unfold enc2
  have : packL X (List.replicate 24 0) = 0 := by decide +kernel
  rw [this]
  simp only [Nat.add_eq,Nat.mul_eq,Nat.pow_eq,zero_mul,mul_zero,zero_add]
theorem block_one {w : WD} {l : Fin 13} {sl : ℝ} {T N K n₀ : ℕ} (h : Src m u μ d C M σ) (hw : CDok μ d (σ l) (eL l) (eR l) w.l l sl)
    (hL : ∀ c, |UL c-C c-eL c| ≤ σ c) (hR : ∀ c, |UR c-C c-eR c| ≤ σ c) (hT : ∀ n ≤ 1100, PHok (phT T n) n) (hN : N ≤ 1101) (h₀ : n₀+N ≤ 1101)
    (y : ℕ → ℝ) (hy : ∀ n < N, y n = C l+sl*((n₀+n:ℕ)/125))
    (hφ : ∀ n < N, Rest m u (y n) {l}*S ≤ w.eF) (hK : runN (fun i => nd1 T w (Nat.add n₀ i)) N = K) (hlt : K < X^432) :
    DigOK (C l) (σ l) (eL l) (eR l) sl 0 (sN m u y (fun n => f2 (fnc m u M UL UR (y n) l) 0) N)
      (sE m u y (fun n => f2 (fnc m u M UL UR (y n) l) 0) N) (sS m u y N) (fun j => (dig K j:ℝ)) ∧
    ∀ n < N, ∀ i, |f2 (fnc m u M UL UR (y n) l) 0 i| *S ≤ w.FM.getD i 0 := by
  let P (n : ℕ) (a : ℕ → ℕ) : Prop :=
    DigOK (C l) (σ l) (eL l) (eR l) sl 0 (fun t i => ker (y n) (Mu m u (y n)) t*f2 (fnc m u M UL UR (y n) l) 0 i)
      (fun t i => edg (y n) (Mu m u (y n)) t*f2 (fnc m u M UL UR (y n) l) 0 i) (fun t => slo (y n) (Mu m u (y n)) t) (fun j => (a j:ℝ)) ∧
    ∀ i, |f2 (fnc m u M UL UR (y n) l) 0 i| *S ≤ w.FM.getD i 0
  obtain ⟨a,ha,hd⟩ := block_digits (P:=P) hN (fun n hn => by
    refine nd1_spec (Q:=fun v => ∃ a : ℕ → ℕ, ∃ z, v = ∑ j ∈ range 432, a j*X^j+z*X^432 ∧ (z = 0 → (∀ j, a j < 2^225) ∧ P n a))
      h hw hL hR (n:=Nat.add n₀ n) (by simp only [Nat.add_eq]; omega) (hy n hn) (hT _ (by simp only [Nat.add_eq]; omega)) (hφ n hn) ?_
    intro F V L z hl₁ H
    rw [enc1_eq]
    refine ⟨_,z,enc2_sum F V V L _ _ _ _ _ z hl₁ (by simp),fun hz => ?_⟩
    obtain ⟨t₁,t,b₁,b₂,b₄⟩ := H hz (phT_lt _ _)
    exact ⟨ad_lt b₁ b₂ b₂ b₄ (by simp) (phT_lt _ _) (by norm_num) (by simp only [Nat.add_eq]; omega) (by norm_num),dig_left t₁,t⟩) hK hlt
  have hc (j : ℕ) (hj : j < 432) : ∑ n ∈ range N, (a n j:ℝ) = (dig K j:ℝ) := by rw [hd j hj]; push_cast; rfl
  exact ⟨(DigOK.sum N fun n hn => (ha n hn).1).congr (by norm_num) hc,fun n hn => (ha n hn).2⟩
end
end Wits.Gaussian.V14.Red.EP

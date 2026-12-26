/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseRays

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

def scan7 (F : ℕ → ℤ) : ℕ → ℕ → ℤ × ℤ → ℤ
  | 0,_,_ => 0
  | n+1,j,s => s.1*F j + scan7 F n (j+1) (step7 s)

theorem scan7_eq (F : ℕ → ℤ) (u : ℤ) (r : Bool) (n j : ℕ) :
    scan7 F n j (walk7 u r j) =
      ∑ k ∈ Finset.range n, (walk7 u r (j+k)).1 * F (j+k) := by
  induction n generalizing j with
  | zero => simp [scan7]
  | succ n ih =>
    rw [scan7,← walk7,ih,Finset.sum_range_succ',add_comm]
    simp only [Nat.add_zero,show ∀ k, j+1+k=j+(k+1) from fun k => by omega]

def side7 (F : ℤ → ℤ) (s : Finset ℤ) (u : ℤ) (r : Bool) :=
  scan7 (fun j => if index7At u r j ∈ s then F (index7At u r j) else 0)
    3105 0 (walk7 u r 0)

def double7 (F : ℤ → ℤ) (s : Finset ℤ) (u : ℤ) := side7 F s u true + side7 F s u false

def locate (u : ℤ) (i : Bool × Fin 3105) := index7At u i.1 i.2.val

theorem locate_inj (u : ℤ) : Function.Injective (locate u) := by
  intro a b he
  have ha := distance_at u a.1 a.2.val
  have hb := distance_at u b.1 b.2.val
  unfold locate at he
  rw [he] at ha
  exact Prod.ext (ha.2.symm.trans hb.2) (Fin.ext (ha.1.symm.trans hb.1))

theorem side7_eq (F : ℤ → ℤ) (s : Finset ℤ) (u : ℤ) (r : Bool) :
    side7 F s u r = ∑ j : Fin 3105,
      if index7At u r j.val ∈ s then (walk7 u r j.val).1 * F (index7At u r j.val) else 0 := by
  rw [side7,scan7_eq]
  simp only [Nat.zero_add,mul_ite,mul_zero]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

theorem double7_eq (F : ℤ → ℤ) (s : Finset ℤ) (u : ℤ) :
    double7 F s u = ∑ k ∈ s, mesh430 u k * F k := by
  have hb : double7 F s u =
      ∑ i ∈ Finset.univ.filter (fun i : Bool × Fin 3105 => locate u i ∈ s),
        (walk7 u i.1 i.2.val).1 * F (locate u i) := by
    rw [Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_bool,double7,side7_eq,side7_eq]
    rfl
  rw [hb,← Finset.sum_filter_of_ne (s:=s) (p:=fun k => distance135 u k < 3105)
    (f:=fun k => mesh430 u k * F k) (by
      intro k _ hn
      by_contra hh
      exact hn (by change mesh430 u k * F k = 0; rw [mesh7_eq,mesh7,if_neg hh,zero_mul]))]
  refine Finset.sum_bij (fun a _ => locate u a) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2,by
      change distance135 u (index7At u i.1 i.2.val) < 3105
      rw [(distance_at _ _ _).1];exact i.2.isLt⟩
  · exact fun _ _ _ _ h => locate_inj u h
  · intro k hk
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hk
    let i : Bool × Fin 3105 := (decide (left135 u < k),⟨distance135 u k,h₂⟩)
    have hi : locate u i = k := index_at u k
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.symm ▸ h₁⟩,hi⟩
  · intro i _
    exact congrArg (· * F (locate u i)) (mesh_at u i.1 i.2.isLt).symm

end Wits.Gaussian.V14.Phase

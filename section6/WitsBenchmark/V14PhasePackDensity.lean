/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhasePackLedger_M

@[expose] public section

namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200


def unit896 : ℕ := 2^896

theorem domain7 {p : RayRow} (hp : inDomain7 p = true) :
    -7000 ≤ leftIndex p ∧ leftIndex p ≤ 7000 ∧
    -64*(unit430:ℤ) ≤ p.u ∧ p.u ≤ 64*(unit430:ℤ) ∧ p.m ≤ unit430 := of_decide_eq_true hp

theorem tag7_eq (p : RayRow) :
    tag7 p = p.m + p.m*(p.u+64*unit430).toNat*unit896 := by
  unfold tag7
  rw [Nat.shiftLeft_eq,← mul_assoc]
  rfl

theorem tag7_bound {p : RayRow} (hp : inDomain7 p = true) :
    tag7 p ≤ full7 + full7*hlimit*unit896 := by
  obtain ⟨_,_,_,hu,hm⟩ := domain7 hp
  have h : (p.u+64*unit430).toNat ≤ hlimit := by
    change (p.u+64*unit430).toNat ≤ 128*unit430
    omega
  rw [tag7_eq]
  exact Nat.add_le_add hm (Nat.mul_le_mul_right _ (Nat.mul_le_mul hm h))

theorem list7_map {α : Type} (rows : List RayRow) [AddCommMonoid α] (f : RayRow → α) :
    (rows.map f).sum = ∑ i, f (rows.get i) := by
  have he := List.sum_ofFn (f:=f ∘ rows.get)
  rw [← List.map_ofFn,List.ofFn_get] at he
  exact he

theorem count7 {α : Type} (s : Finset α) (hs : s.card ≤ 648)
    (w : α → Directions → ℕ) (hw : ∀ i ∈ s, ∀ j, w i j ≤ full7)
    (z : α → ℕ) (hz : ∀ i ∈ s, z i ≤ full7 + full7*hlimit*unit896) :
    (∑ p ∈ s ×ˢ (Finset.univ : Finset Directions), w p.1 p.2 * z p.1) < R7 := by
  have hb : ∀ p ∈ s ×ˢ (Finset.univ : Finset Directions),
      w p.1 p.2 * z p.1 ≤ full7 * (full7 + full7*hlimit*unit896) := by
    intro p hp
    have hi := (Finset.mem_product.mp hp).1
    exact Nat.mul_le_mul (hw _ hi _) (hz _ hi)
  have hk := summed_cap hb
  rw [Finset.card_product,directions_size] at hk
  exact lt_of_le_of_lt (hk.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)))
    (by decide +kernel)

theorem weighted7 {α : Type} (s : Finset α) (w : α → Directions → ℕ) (z e : α → ℕ) :
    (∑ i ∈ s, slide7 (packet7 (w i) * z i) (e i)) =
      polynomial7 (s ×ˢ Finset.univ) (fun p => w p.1 p.2 * z p.1)
        (fun p => e p.1 + place p.2) := by
  rw [polynomial7,Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slide7_eq,packet7,polynomial7,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

def hits7 (a : Directions → ℕ) (b k : ℕ) :=
  ∑ j, if b + place j = k then a j else 0

theorem density_read {c d : ℕ} (rows : List RayRow) (a : RayRow → Directions → ℕ)
    (hs : rows.length ≤ 648) (hb : ∀ p ∈ rows, ∀ j, a p j ≤ full7)
    (hz : ∀ p ∈ rows, inDomain7 p = true) (hr : ∀ p ∈ rows, rawPulse c p = packet7 (a p))
    (hd : (rows.map (credit7 c)).sum = d) (k : ℕ) :
    read7 d k = (rows.map fun p => hits7 (a p) (anchor7 p) k * tag7 p).sum := by
  let g := rows.get
  let s : Finset (Fin rows.length) := Finset.univ
  have hc : s.card ≤ 648 := by simpa [s] using hs
  have hi : ∀ i, g i ∈ rows := fun i => List.get_mem _ _
  have hh := count7 s hc (fun i => a (g i)) (fun i _ => hb _ (hi i))
    (fun i => tag7 (g i)) (fun i _ => tag7_bound (hz _ (hi i)))
  have he : d = ∑ i ∈ s, slide7 (packet7 (a (g i)) * tag7 (g i)) (anchor7 (g i)) := by
    rw [← hd,list7_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun x => slide7 (x * tag7 (g i)) (anchor7 (g i))) (hr _ (hi i))
  rw [he,weighted7 s (fun i => a (g i)) (fun i => tag7 (g i)) (fun i => anchor7 (g i)),
    polynomial_read _ _ _ _ hh,line7,Finset.sum_product,list7_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hits7,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ite_mul,zero_mul,g]

end Wits.Gaussian.V14.Phase

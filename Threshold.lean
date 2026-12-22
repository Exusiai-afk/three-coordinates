import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- The first power whose independence number beats the product construction.
   A code is indexed by 0,...,N-1. The first d coordinates of each row are used.
   Separation forces the rows to be distinct. -/
namespace Threshold
open Finset

def Gap (p q x y : ℕ) : Prop :=
  (x + q ≤ y ∧ y + q ≤ x + p) ∨ (y + q ≤ x ∧ x + q ≤ y + p)

instance (p q x y : ℕ) : Decidable (Gap p q x y) := by unfold Gap; infer_instance

def Code (p q d N : ℕ) (w : ℕ → ℕ → ℕ) : Prop :=
  (∀ a < N, ∀ i < d, w a i < p) ∧
  ∀ a < N, ∀ b < N, a ≠ b → ∃ i < d, Gap p q (w a i) (w b i)

def Beats (p q k d : ℕ) : Prop := ∃ N, k ^ d < N ∧ ∃ w, Code p q d N w

def FirstThree (p q k : ℕ) : Prop :=
  Beats p q k 3 ∧ ∀ d < 3, ¬ Beats p q k d

theorem gap_comm {p q x y : ℕ} (h : Gap p q x y) : Gap p q y x := h.symm

private theorem roll {x i p : ℕ} (hx : x < p) (hi : i < p) :
    (x + i) % p = x + i ∨ (x + i) % p + p = x + i := by
  by_cases h : x + i < p
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    rw [Nat.mod_eq_sub_mod (by omega : p ≤ x + i), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem meet {x i y j p q : ℕ} (hx : x < p) (hy : y < p)
    (hi : i < q) (hj : j < q) (hq : q ≤ p)
    (e : (x + i) % p = (y + j) % p) :
    ¬ Gap p q x y ∧ (x = y → i = j) := by
  have a := roll hx (hi.trans_le hq)
  have b := roll hy (hj.trans_le hq)
  unfold Gap
  omega

theorem line {α : Type} [DecidableEq α] {p q k : ℕ} (hq : q ≤ p)
    (hp : p < (k + 1) * q) (S : Finset α) (x : α → ℕ)
    (hx : ∀ a ∈ S, x a < p)
    (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Gap p q (x a) (x b)) :
    S.card ≤ k := by
  have bound : (S ×ˢ range q).card ≤ (range p).card := by
    apply card_le_card_of_injOn (fun a => (x a.1 + a.2) % p)
    · intro a ha
      exact mem_range.mpr (Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt (hx a.1 (mem_product.mp ha).1)))
    · intro a ha b hb eq
      obtain ⟨a1,a2⟩ := mem_product.mp ha
      obtain ⟨b1,b2⟩ := mem_product.mp hb
      have m := meet (hx _ a1) (hx _ b1) (mem_range.mp a2) (mem_range.mp b2) hq eq
      have h : a.1 = b.1 := by
        by_contra ne
        exact m.1 (hd _ a1 _ b1 ne)
      exact Prod.ext h (m.2 (congrArg x h))
  rw [card_product, card_range, card_range] at bound
  by_contra! h
  exact (not_lt.mpr ((Nat.mul_le_mul_right q h).trans bound)) hp

private theorem sum_bound {k : ℕ} {f : ℕ → ℕ} (S : Finset ℕ)
    (h : ∀ i, f i ≤ k) : ∑ i ∈ S, f i ≤ S.card * k := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, Nat.succ_mul]
    exact (Nat.add_le_add (h a) ih).trans_eq (Nat.add_comm _ _)

theorem plane {p q k N : ℕ} {w : ℕ → ℕ → ℕ}
    (hq : q ≤ p) (hp : p < (k + 1) * q) (hw : Code p q 2 N w) :
    N * q ≤ p * k := by
  let S := range N ×ˢ range q
  let f := fun a : ℕ × ℕ => (w a.1 0 + a.2) % p
  have inside (a) (ha : a ∈ S) : a.1 < N := mem_range.mp (mem_product.mp ha).1
  have ht : Set.MapsTo f (↑S) (↑(range p)) := by
    intro a ha
    exact mem_range.mpr (Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt (hw.1 _ (inside _ ha) 0 (by decide))))
  have hb (i : ℕ) : (S.filter fun a => f a = i).card ≤ k := by
    apply line hq hp _ (fun a => w a.1 1)
    · intro a ha
      exact hw.1 _ (inside _ (mem_filter.mp ha).1) 1 (by decide)
    intro a ha b hb ne
    obtain ⟨as', af⟩ := mem_filter.mp ha
    obtain ⟨bs', bf⟩ := mem_filter.mp hb
    have an := inside _ as'
    have bn := inside _ bs'
    have hm := meet (hw.1 _ an 0 (by decide)) (hw.1 _ bn 0 (by decide))
      (mem_range.mp (mem_product.mp as').2) (mem_range.mp (mem_product.mp bs').2)
      hq (af.trans bf.symm)
    have ab : a.1 ≠ b.1 := fun e => ne (Prod.ext e (hm.2 (by rw [e])))
    obtain ⟨j,hj,hg⟩ := hw.2 _ an _ bn ab
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact (hm.1 hg).elim
    · exact hg
  have main := (card_eq_sum_card_fiberwise ht).trans_le (sum_bound (range p) hb)
  simpa only [S, card_product, card_range] using main

theorem upper {p q k : ℕ} (h : k * q ≤ p) (hk : 0 < k)
    (top : p * k < (k^2 + 1) * q) : ∀ d < 3, ¬ Beats p q k d := by
  have qp : q ≤ p := (Nat.le_mul_of_pos_left q hk).trans h
  have hp : p < (k+1)*q := by
    by_contra! he
    have m := Nat.mul_le_mul_right k he
    have e : (k^2+1)*q ≤ (k+1)*q*k := by
      calc
        _ ≤ (k^2+k)*q := Nat.mul_le_mul_right q (by omega)
        _ = _ := by ring
    exact (not_lt.mpr (e.trans m)) top
  rintro d hd ⟨N,hn,w,hw⟩
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
  · rw [pow_zero] at hn
    obtain ⟨j,hj,_⟩ := hw.2 0 (by omega) 1 hn (by decide)
    omega
  · rw [pow_one] at hn
    have a : (range N).card ≤ k := by
      apply line qp hp _ (fun i => w i 0)
      · exact fun i hi => hw.1 _ (mem_range.mp hi) 0 (by decide)
      intro a ha b hb ne
      obtain ⟨j,hj,hg⟩ := hw.2 _ (mem_range.mp ha) _ (mem_range.mp hb) ne
      rwa [show j = 0 by omega] at hg
    rw [card_range] at a
    omega
  · exact (not_lt.mpr ((Nat.mul_le_mul_right q hn).trans (plane qp hp hw))) top

private theorem scale_gap {p q P Q x y : ℕ} (hq : 0 < q) (hp : p*Q ≤ P*q)
    (a : x + q ≤ y) (b : y + q ≤ x + p) :
    x*Q/q + Q ≤ y*Q/q ∧ y*Q/q + Q ≤ x*Q/q + P := by
  constructor
  · rw [← Nat.add_mul_div_right _ Q hq]
    apply Nat.div_le_div_right
    rw [Nat.mul_comm Q q, ← Nat.add_mul]
    exact Nat.mul_le_mul_right Q a
  · rw [← Nat.add_mul_div_right _ Q hq, ← Nat.add_mul_div_right _ P hq]
    apply Nat.div_le_div_right
    rw [Nat.mul_comm Q q, ← Nat.add_mul]
    exact (Nat.mul_le_mul_right Q b).trans (by rw [Nat.add_mul]; omega)

theorem raise_ratio {p q P Q k d : ℕ} (hq : 0 < q) (hQ : 0 < Q)
    (hp : p*Q ≤ P*q) (h : Beats p q k d) : Beats P Q k d := by
  obtain ⟨N,hN,w,hw⟩ := h
  refine ⟨N,hN,fun a i => w a i * Q / q, ?_, ?_⟩
  · intro a ha i hi
    exact (Nat.div_lt_iff_lt_mul hq).mpr ((Nat.mul_lt_mul_of_pos_right (hw.1 _ ha _ hi) hQ).trans_le hp)
  · intro a ha b hb ne
    obtain ⟨i,hi,hg⟩ := hw.2 a ha b hb ne
    refine ⟨i,hi,?_⟩
    rcases hg with h | h
    · exact Or.inl (scale_gap hq hp h.1 h.2)
    · exact Or.inr (scale_gap hq hp h.1 h.2)

private theorem residue_step {p x t q : ℕ} (ht : q ≤ t) (ht' : t + q ≤ p) :
    Gap p q (x % p) ((x + t) % p) := by
  by_cases h : q = 0 ∧ p = 0
  · obtain ⟨rfl,rfl⟩ := h
    have : t = 0 := by omega
    unfold Gap
    omega
  have hp : 0 < p := by omega
  have hx := Nat.mod_lt x hp
  rw [← Nat.mod_add_mod]
  by_cases a : x % p + t < p
  · rw [Nat.mod_eq_of_lt a]
    exact Or.inl (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega : p ≤ x % p + t), Nat.mod_eq_of_lt (by omega : x % p + t - p < p)]
    exact Or.inr (by omega)

private theorem small_step {k a b : ℕ} (ab : a < b) (h : b < a+k) :
    Gap (k^2+1) k (a*k % (k^2+1)) (b*k % (k^2+1)) := by
  have ht := Nat.mul_le_mul_right k (show 1 ≤ b-a by omega)
  have ht' := Nat.mul_le_mul_right k (show b-a+1 ≤ k by omega)
  rw [Nat.add_mul, one_mul, ← pow_two] at ht'
  rw [one_mul] at ht
  have e : b*k = a*k + (b-a)*k := by rw [← Nat.add_mul, Nat.add_sub_of_le ab.le]
  rw [e]
  exact residue_step ht (by omega)

theorem square_grid (k : ℕ) : Beats (k^2+1) k k 2 := by
  let N := k^2+1
  let w := fun a i : ℕ => if i = 0 then a else a*k % N
  refine ⟨N, Nat.lt_succ_self _, w, ?_, ?_⟩
  · intro a ha i _
    change (if i = 0 then a else a*k % N) < N
    split
    · exact ha
    · exact Nat.mod_lt _ (by unfold N; omega)
  have ord (a b : ℕ) (_ha : a < N) (hb : b < N) (ab : a < b) :
      ∃ i < 2, Gap N k (w a i) (w b i) := by
    by_cases h : b < a+k
    · exact ⟨1,by decide,small_step ab h⟩
    by_cases g : b+k ≤ a+N
    · exact ⟨0,by decide,Or.inl ⟨by change a+k ≤ b; omega,g⟩⟩
    have e := small_step (show b < a+N by omega) (show a+N < b+k by omega)
    rw [Nat.add_mul, Nat.mul_comm N k, Nat.add_mul_mod_self_right] at e
    exact ⟨1,by decide,gap_comm e⟩
  intro a ha b hb ne
  rcases Nat.lt_or_gt_of_ne ne with ab | ba
  · exact ord a b ha hb ab
  · obtain ⟨i,hi,hg⟩ := ord b a hb ha ba
    exact ⟨i,hi,gap_comm hg⟩

theorem sharp {p q k : ℕ} (hk : 0 < k) (hQ : 0 < q)
    (h : Beats (k*(k+1)+1) (k+1) k 3)
    (low : (k*(k+1)+1)*q ≤ p*(k+1)) :
    FirstThree p q k ↔ p*k < (k^2+1)*q := by
  constructor
  · intro H
    by_contra! hh
    exact H.2 2 (by decide) (raise_ratio hk hQ hh (square_grid k))
  · intro hh
    have hkp : k*q ≤ p := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
      calc
        k*q*(k+1) = k*(k+1)*q := by ring
        _ ≤ _ := (Nat.mul_le_mul_right q (Nat.le_succ _)).trans low
    exact ⟨raise_ratio (by omega) hQ low h,upper hkp hk hh⟩

end Threshold




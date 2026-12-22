import Threshold
/- A checker for a k-ary good box, and an independent direct check on its image.
   No solver or search algorithm is included in the trusted assumptions. -/
namespace Threshold

def boundary (k n x : ℕ) : Prop := x = 1 ∨ x = k*n ∨ 2 ≤ x%k

def related (k x y : ℕ) : Prop :=
  (x < y ∧ (y-x = 1 ∨ 2 ≤ (y-x)%k)) ∨
  (y < x ∧ (x-y = 1 ∨ 2 ≤ (x-y)%k))

instance (k n x : ℕ) : Decidable (boundary k n x) := by unfold boundary; infer_instance
instance (k x y : ℕ) : Decidable (related k x y) := by unfold related; infer_instance

def Good3 (k n : ℕ) : Prop :=
  ∃ w : ℕ → ℕ → ℕ,
    (∀ a < k^3, (∀ i < 3, 1 ≤ w a i ∧ w a i ≤ k*n) ∧ ∃ i < 3, boundary k n (w a i)) ∧
    ∀ a < k^3, ∀ b < k^3, a ≠ b → ∃ i < 3, related k (w a i) (w b i)

abbrev Rows := Array Nat

def readRow (A : Rows) (a i : ℕ) := A[3*a+i]?.getD 0

def imageRow (k : ℕ) (A : Rows) (a i : ℕ) :=
  if a = k^3 then 0 else
    ((k*(k+1)+1 - (k+1)) * readRow A a i) % (k*(k+1)+1)

def check3 (N : ℕ) (cell : ℕ → ℕ → Bool) (someCell : ℕ → ℕ → Bool)
    (pair : ℕ → ℕ → ℕ → Bool) : Bool :=
  (List.range N).all fun a =>
    ((List.range 3).all (cell a) && (List.range 3).any (someCell a)) &&
    (List.range a).all fun b => (List.range 3).any (pair a b)

theorem check3_spec {N : ℕ} {f g : ℕ → ℕ → Bool} {r : ℕ → ℕ → ℕ → Bool} :
    check3 N f g r = true ↔ ∀ a < N,
    ((∀ i < 3, f a i = true) ∧ (∃ i < 3, g a i = true)) ∧
    ∀ b < a, ∃ i < 3, r a b i = true := by
  simp only [check3,List.all_eq_true,List.mem_range,Bool.and_eq_true,List.any_eq_true]

def validate (k : ℕ) (A : Rows) : Bool :=
  let w := readRow A
  let v := imageRow k A
  let p := k*(k+1)+1
  check3 (k^3) (fun a i => decide (1 ≤ w a i ∧ w a i ≤ k*(k+1)))
    (fun a i => decide (boundary k (k+1) (w a i)))
    (fun a b i => decide (related k (w a i) (w b i))) &&
  check3 (k^3+1) (fun a i => decide (v a i < p)) (fun _ _ => true)
    (fun a b i => decide (Gap p (k+1) (v a i) (v b i)))

theorem sound {k : ℕ} {A : Rows} (h : validate k A = true) :
    Good3 k (k+1) ∧ Beats (k*(k+1)+1) (k+1) k 3 := by
  simp only [validate,Bool.and_eq_true,check3_spec,decide_eq_true_eq] at h
  obtain ⟨hb,hc⟩ := h
  constructor
  · refine ⟨readRow A,fun a ha => (hb a ha).1,?_⟩
    intro a ha b hb' ne
    rcases Nat.lt_or_gt_of_ne ne with ab | ba
    · obtain ⟨i,hi,rel⟩ := (hb b hb').2 a ab
      exact ⟨i,hi,Or.symm rel⟩
    · exact (hb a ha).2 b ba
  · refine ⟨k^3+1,Nat.lt_succ_self _,imageRow k A,fun a ha => (hc a ha).1.1,?_⟩
    intro a ha b hb' ne
    rcases Nat.lt_or_gt_of_ne ne with ab | ba
    · obtain ⟨i,hi,g⟩ := (hc b hb').2 a ab
      exact ⟨i,hi,gap_comm g⟩
    · exact (hc a ha).2 b ba
end Threshold

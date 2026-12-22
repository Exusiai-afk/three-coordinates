import Checker

namespace Threshold

def Good (k n d : ℕ) : Prop :=
  ∃ w : ℕ → ℕ → ℕ,
    (∀ a < k^d, (∀ i < d, 1 ≤ w a i ∧ w a i ≤ k*n) ∧ ∃ i < d, boundary k n (w a i)) ∧
    ∀ a < k^d, ∀ b < k^d, a ≠ b → ∃ i < d, related k (w a i) (w b i)

def MinDim (k d : ℕ) := Good k (k+1) d ∧ ∀ j < d, ¬ Good k (k+1) j

def pos (k x : ℕ) := (k*k*x) % (k*(k+1)+1)

def bridgeTest (k : ℕ) : Bool :=
  let p := k*(k+1)+1
  (List.range p).all fun x =>
    (x == 0) || (decide (boundary k (k+1) x → Gap p (k+1) (pos k x) 0) &&
      (List.range p).all fun y => (y == 0) ||
        decide (related k x y → Gap p (k+1) (pos k x) (pos k y)))

theorem transfer {k d : ℕ} (lo : 3 ≤ k) (hi : k ≤ 11) (h : Good k (k+1) d) :
    Beats (k*(k+1)+1) (k+1) k d := by
  have B : (List.range 12).all (fun t => decide (3 ≤ t → bridgeTest t = true)) = true := by
    native_decide
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at B
  have b := B k (by omega) lo
  simp only [bridgeTest,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.and_eq_true,decide_eq_true_eq] at b
  obtain ⟨w,hw,hs⟩ := h
  let v := fun a i => if a < k^d then pos k (w a i) else 0
  refine ⟨k^d+1,Nat.lt_succ_self _,v,?_,?_⟩
  · intro a _ i _
    unfold v
    split
    · exact Nat.mod_lt _ (Nat.succ_pos _)
    · exact Nat.succ_pos _
  have toZero (a) (ha : a < k^d) (z) (hz : ¬ z < k^d) :
      ∃ i < d, Gap (k*(k+1)+1) (k+1) (v a i) (v z i) := by
    obtain ⟨i,hi,bd⟩ := (hw a ha).2
    have H := (hw a ha).1 i hi
    have E := (b (w a i) (by omega)).resolve_left (by omega)
    exact ⟨i,hi,by simpa only [v, if_pos ha,if_neg hz] using E.1 bd⟩
  intro a ha c hc ne
  by_cases aa : a < k^d
  · by_cases cc : c < k^d
    · obtain ⟨i,hi,rel⟩ := hs a aa c cc ne
      have H := (hw a aa).1 i hi
      have G := (hw c cc).1 i hi
      have E := (b (w a i) (by omega)).resolve_left (by omega)
      have F := (E.2 (w c i) (by omega)).resolve_left (by omega)
      exact ⟨i,hi,by simpa only [v,if_pos aa,if_pos cc] using F rel⟩
    · exact toZero a aa c cc
  · obtain ⟨i,hi,g⟩ := toZero c (by omega) a aa
    exact ⟨i,hi,gap_comm g⟩

theorem at_least_three {k : ℕ} (lo : 3 ≤ k) (hi : k ≤ 11) :
    ∀ j < 3, ¬ Good k (k+1) j := by
  intro j hj g
  have E : (k^2+1)*(k+1) = (k*(k+1)+1)*k + 1 := by ring
  exact upper (Nat.le_succ (k*(k+1))) (by omega)
    (lt_of_lt_of_eq (Nat.lt_succ_self _) E.symm) j hj (transfer lo hi g)

-- Expand B_k(1) twice more after obtaining B_k(k,k). Truncate the last blocks.
def fourRow (k a i : ℕ) :=
  let s := a / k / k / k + 1
  let j := a / k / k % k
  let base := if i < 2 then s+k*j else k*s-j
  let t := if i < 2 then a / k % k else a % k
  let x := if i%2 = 0 then base+k*t else k*base-t
  if x ≤ k*(k+1) then x else k*k+1+(x-1)%k

def fourCheck (k : ℕ) : Bool :=
  let w := fourRow k
  let L := List.range 4
  (List.range (k^4)).all fun a =>
    ((L.all fun i => decide (1 ≤ w a i ∧ w a i ≤ k*(k+1))) &&
      L.any fun i => decide (boundary k (k+1) (w a i))) &&
    (List.range a).all fun b => L.any fun i => decide (related k (w a i) (w b i))

theorem four {k : ℕ} (lo : 3 ≤ k) (hi : k ≤ 5) : Good k (k+1) 4 := by
  have h : fourCheck k = true := by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl <;> native_decide
  simp only [fourCheck,List.all_eq_true,List.mem_range,Bool.and_eq_true,List.any_eq_true,
    decide_eq_true_eq] at h
  refine ⟨fourRow k,fun a ha => (h a ha).1,?_⟩
  intro a ha b hb ne
  rcases Nat.lt_or_gt_of_ne ne with ab | ba
  · obtain ⟨i,hi,rel⟩ := (h b hb).2 a ab
    exact ⟨i,hi,Or.symm rel⟩
  · exact (h a ha).2 b ba

end Threshold

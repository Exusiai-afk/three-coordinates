import Boxes
import Dimension
import No3
import No4
import No5

namespace Threshold

theorem small_no {k : ℕ} (lo : 3 ≤ k) (hi : k ≤ 5) : ¬ Good k (k+1) 3 := by
  rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl
  · exact Local.no3
  · exact Local.no4
  · exact Local.no5

theorem min_dimension {k : ℕ} (lo : 3 ≤ k) (hi : k ≤ 11) :
    MinDim k (if k < 6 then 4 else 3) := by
  split
  · refine ⟨four lo (by omega),?_⟩
    intro j hj
    rcases (by omega : j < 3 ∨ j = 3) with lt | rfl
    · exact at_least_three lo hi j lt
    · exact small_no lo (by omega)
  · exact ⟨(witnesses (by omega) hi).1,at_least_three lo hi⟩

theorem first_arity : Good 6 7 3 ∧ ∀ k, 3 ≤ k → Good k (k+1) 3 → 6 ≤ k := by
  refine ⟨(witnesses (k:=6) (by decide) (by decide)).1,?_⟩
  intro k hk g
  by_contra! h
  exact small_no hk (by omega) g

end Threshold

import Checker
import Mathlib.Data.Fintype.Card
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

/- Clauses are not trusted. Check that each one follows from one or two
   skeleton rows and their residues. A solver need not produce all valid
   clauses. A contradiction in any verified subset suffices. -/
namespace Threshold.Local
open Std.Sat Std.Tactic.BVDecide

abbrev R := ℕ × ℕ × ℕ
abbrev Point := R → ℕ → ℕ
def valid (k : ℕ) (a : R) : Bool := decide (a.1 < k ∧ a.2.1 < k ∧ a.2.2 < k)
def digit (a : R) (i : ℕ) := if i=0 then a.1 else if i=1 then a.2.1 else a.2.2
def allowed (k : ℕ) (a : R) (i x : ℕ) : Bool :=
  decide (1 ≤ x ∧ x ≤ k*(k+1) ∧ x%k = digit a i)
def need (k : ℕ) (a b : R) (x y : ℕ) : Bool :=
  if a = b then decide (boundary k (k+1) x) else decide (related k x y)

structure Table (k : ℕ) (w : Point) : Prop where
  entries : ∀ a, valid k a → ∀ i < 3, allowed k a i (w a i)
  witness : ∀ a b, valid k a → valid k b → ∃ i < 3, need k a b (w a i) (w b i)

private theorem mod_diff {k x y : ℕ} (hk : 2 ≤ k) (hm : x%k = y%k)
    (h : x < y ∧ (y-x = 1 ∨ 2 ≤ (y-x)%k)) : False := by
  have hx := Nat.mod_add_div x k
  have hy := Nat.mod_add_div y k
  have d : y-x = k*(y/k-x/k) := by rw [Nat.mul_sub_left_distrib]; omega
  have z : (y-x)%k = 0 := by rw [d, Nat.mul_mod_right]
  rcases h.2 with he | he
  · rw [he, Nat.mod_eq_of_lt (by omega : 1 < k)] at z
    omega
  · omega

theorem table_of_good {k : ℕ} (hk : 2 ≤ k) (good : Good3 k (k+1)) :
    ∃ w, Table k w := by
  obtain ⟨u,hu,sep⟩ := good
  let r := fun (a : Fin (k^3)) (i : ℕ) => (⟨u a.val i % k,Nat.mod_lt _ (by omega)⟩ : Fin k)
  let f := fun a : Fin (k^3) => (r a 0,r a 1,r a 2)
  have bij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨?_,by simp only [Fintype.card_prod,Fintype.card_fin]; ring⟩
    intro a b eq
    by_contra ne
    obtain ⟨i,hi,h⟩ := sep _ a.isLt _ b.isLt (fun e => ne (Fin.ext e))
    simp only [f, Prod.mk.injEq] at eq
    have e : r a i = r b i := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact eq.1
      · exact eq.2.1
      · exact eq.2.2
    have hm : u a.val i % k = u b.val i % k := congrArg Fin.val e
    exact h.elim (mod_diff hk hm) (mod_diff hk hm.symm)
  have select (a : R) : ∃ t : Fin (k^3), valid k a →
      ∀ i < 3, u t.val i % k = digit a i := by
    by_cases h : valid k a
    · have hh := h
      simp only [valid,decide_eq_true_eq] at hh
      obtain ⟨t,ht⟩ := bij.2 (⟨a.1,hh.1⟩,⟨a.2.1,hh.2.1⟩,⟨a.2.2,hh.2.2⟩)
      simp only [f,Prod.mk.injEq] at ht
      refine ⟨t,fun _ i hi => ?_⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact congrArg Fin.val ht.1
      · exact congrArg Fin.val ht.2.1
      · exact congrArg Fin.val ht.2.2
    · exact ⟨⟨0,by positivity⟩,fun h' => (h h').elim⟩
  choose t ht using select
  refine ⟨fun a => u (t a).val,⟨?_,?_⟩⟩
  · intro a ha i hi
    have H := (hu _ (t a).isLt).1 i hi
    exact decide_eq_true ⟨H.1,H.2,ht a ha i hi⟩
  intro a b ha hb
  by_cases e : a = b
  · subst b
    obtain ⟨i,hi,h⟩ := (hu _ (t a).isLt).2
    exact ⟨i,hi,by simp [need,h]⟩
  · have ne : (t a).val ≠ (t b).val := by
      intro he
      have E (i) (hi : i < 3) : digit a i = digit b i := by
        rw [← ht a ha i hi, ← ht b hb i hi, he]
      exact e (Prod.ext (E 0 (by decide)) (Prod.ext (E 1 (by decide)) (E 2 (by decide))))
    obtain ⟨i,hi,h⟩ := sep _ (t a).isLt _ (t b).isLt ne
    exact ⟨i,hi,by simp [need,e,h]⟩

structure Atom where
  a : R
  b : R
  i : ℕ
  j : ℕ
  deriving Inhabited
abbrev Atoms := Array Atom
def value (k : ℕ) (A : Atoms) (w : Point) (id : ℕ) : Bool :=
  let v := A[id]!
  if v.j = 999 then true else if v.j = 0 then decide (related k (w v.a v.i) (w v.b v.i))
    else decide (k*v.j < w v.a v.i)

structure Rule where
  a : R
  b : R
  c : CNF.Clause ℕ

def covers (k : ℕ) (A : Atoms) (r : Rule) (i x y : ℕ) : Bool :=
  let sample : Point := fun t _ => if t = r.a then x else y
  r.c.any fun l =>
    let v := A[l.1]!
    decide (v.i = i ∧ (v.a = r.a ∨ v.a = r.b) ∧ (v.b = r.a ∨ v.b = r.b)) &&
      (value k A sample l.1 == l.2)

def test (k : ℕ) (A : Atoms) (r : Rule) (cond : Bool) (i : ℕ) : Bool :=
  let xs := List.range (k*(k+1)+1)
  xs.all fun x => !(allowed k r.a i x) || xs.all fun y =>
    !(allowed k r.b i y) || (cond && !(need k r.a r.b x y)) || covers k A r i x y

def ok (k : ℕ) (A : Atoms) (r : Rule) : Bool :=
  (valid k r.a && valid k r.b) &&
    ((List.range 3).any (test k A r false) || (List.range 3).all (test k A r true))

theorem rule_sound {k : ℕ} {A : Atoms} {r : Rule} {w : Point}
    (T : Table k w) (h : ok k A r) : r.c.eval (value k A w) = true := by
  simp only [ok,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨ha,hb⟩,cases'⟩ := h
  obtain ⟨i,hi,hc⟩ : ∃ i < 3, covers k A r i (w r.a i) (w r.b i) = true := by
    have step {i : ℕ} (hi : i < 3) (cond : Bool) (good : test k A r cond i = true)
        (hh : cond = true → need k r.a r.b (w r.a i) (w r.b i)) :
        covers k A r i (w r.a i) (w r.b i) = true := by
      have ha' := T.entries _ ha i hi
      have hb' := T.entries _ hb i hi
      have ba := ha'
      have bb := hb'
      simp only [allowed,decide_eq_true_eq] at ba bb
      unfold test at good
      have j := List.all_eq_true.mp good (w r.a i) (List.mem_range.mpr (Nat.lt_succ_of_le ba.2.1))
      simp only [ha',Bool.not_true,Bool.false_or] at j
      have jj := List.all_eq_true.mp j (w r.b i) (List.mem_range.mpr (Nat.lt_succ_of_le bb.2.1))
      cases cond
      · simpa [hb'] using jj
      · simpa [hb',hh rfl] using jj
    rcases cases' with ⟨i,hi,hh⟩ | all
    · exact ⟨i,hi,step hi false hh (by simp)⟩
    · obtain ⟨i,hi,hh⟩ := T.witness _ _ ha hb
      exact ⟨i,hi,step hi true (all i hi) (fun _ => hh)⟩
  simp only [covers,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨l,hl,⟨eq,u,v⟩,hv⟩ := hc
  apply List.any_eq_true.mpr
  refine ⟨l,hl,?_⟩
  have same (a : R) (h' : a = r.a ∨ a = r.b) :
      w a A[l.1]!.i = if a = r.a then w r.a i else w r.b i := by
    rw [eq]
    split
    · congr
    · rcases h' with e | e
      · contradiction
      · rw [e]
  simp only [value] at hv
  simp only [beq_iff_eq,value,same _ u,same _ v]
  exact hv

end Threshold.Local

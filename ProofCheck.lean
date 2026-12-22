import Local
namespace Threshold.Local
open Std.Sat Std.Tactic.BVDecide

def lines (s : String) : List (List ℕ) :=
  ((s.splitOn "\n").filter (· != "")).map fun l =>
    (l.splitOn " ").map fun x => x.toNat?.getD 0

def row (k a b c : ℕ) : R := ((a+1)%k,(b+1)%k,(c+1)%k)

def atoms (k : ℕ) (s : String) : Atoms :=
  ((lines s).map fun
    | [a,b,c,x,y,z,i,j] => Atom.mk (row k a b c) (row k x y z) i j
    | _ => default).toArray

def rules (k : ℕ) (s : String) : List Rule :=
  (lines s).map fun
    | a::b::c::x::y::z::ls => Rule.mk (row k a b c) (row k x y z)
        (ls.map fun l => (l/2, decide (l%2 = 1)))
    | _ => Rule.mk (0,0,0) (0,0,0) []

def accepted (k : ℕ) (vs cs proof : String) : Bool :=
  let A := atoms k vs
  let rs := rules k cs
  rs.all (ok k A) && match LRAT.parseLRATProof proof.toUTF8 with
    | .error _ => false
    | .ok actions => LRAT.check actions (rs.map Rule.c)

theorem exclude {k : ℕ} (hk : 2 ≤ k) {vs cs proof : String}
    (h : accepted k vs cs proof = true) : ¬ Good3 k (k+1) := by
  intro good
  obtain ⟨w,T⟩ := table_of_good hk good
  unfold accepted at h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  split at hb
  · contradiction
  · rename_i actions _
    have hu := LRAT.check_sound actions _ hb (value k (atoms k vs) w)
    have ht : CNF.eval (value k (atoms k vs) w) ((rules k cs).map Rule.c) = true := by
      unfold CNF.eval
      rw [List.all_eq_true]
      intro c hc
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
      exact rule_sound T (List.all_eq_true.mp ha r hr)
    exact Bool.false_ne_true (hu.symm.trans ht)
end Threshold.Local

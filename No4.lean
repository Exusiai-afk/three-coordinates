import ProofCheck
namespace Threshold.Local
set_option maxHeartbeats 0

def vars4 := include_str "vars4.txt"
def clauses4 := include_str "clauses4.txt"
def lrat4 := include_str "proof4.lrat"
theorem no4 : ¬ Good3 4 5 :=
  exclude (k := 4) (by decide) (vs := vars4) (cs := clauses4) (proof := lrat4) (by native_decide)

end Threshold.Local

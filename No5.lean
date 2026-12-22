import ProofCheck
namespace Threshold.Local
set_option maxHeartbeats 0

def vars5 := include_str "vars5.txt"
def clauses5 := include_str "clauses5.txt"
def lrat5 := include_str "proof5.lrat"
theorem no5 : ¬ Good3 5 6 :=
  exclude (k := 5) (by decide) (vs := vars5) (cs := clauses5) (proof := lrat5) (by native_decide)

end Threshold.Local

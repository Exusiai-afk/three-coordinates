import ProofCheck
namespace Threshold.Local
set_option maxHeartbeats 0

def vars3 := include_str "vars3.txt"
def clauses3 := include_str "clauses3.txt"
def lrat3 := include_str "proof3.lrat"
theorem no3 : ¬ Good3 3 4 :=
  exclude (k := 3) (by decide) (vs := vars3) (cs := clauses3) (proof := lrat3) (by native_decide)

end Threshold.Local

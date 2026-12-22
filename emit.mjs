// Regenerate the Lean constants and statements from the numeric certificates.
import { readFileSync, writeFileSync } from 'node:fs';
const data = JSON.parse(readFileSync('boxes.json','utf8'));
const ks = Object.keys(data).map(Number);
const last = ks.at(-1);
if (ks.some((k,i)=>k!==6+i)) throw Error('nonconsecutive keys');
let s = 'import Checker\nnamespace Threshold\nset_option maxRecDepth 8192\nset_option maxHeartbeats 2000000\n';
for(const k of ks){
  const blocks = [];
  for(let i=0;i<data[k].length;i+=30) blocks.push(data[k].slice(i,i+30).join(','));
  s += `
def box${k} : Rows := #[
  ${blocks.join(',\n  ')}]

theorem check${k} : validate ${k} box${k} = true := by native_decide
`;
}
s += `
theorem witnesses {k : ℕ} (lo : 6 ≤ k) (hi : k ≤ ${last}) :
    Good3 k (k+1) ∧ Beats (k*(k+1)+1) (k+1) k 3 := by
  rcases (by omega : ${ks.map(k=>'k = '+k).join(' ∨ ')}) with ${ks.map(()=>'rfl').join(' | ')}
${ks.map(k=>'  · exact sound check'+k).join('\n')}

theorem interval {k p q : ℕ} (lo : 6 ≤ k) (hi : k ≤ ${last}) (hq : 0 < q)
    (low : (k*(k+1)+1)*q ≤ p*(k+1)) :
    FirstThree p q k ↔ p*k < (k^2+1)*q :=
  sharp (by omega) hq (witnesses lo hi).2 low

theorem endpoint {k : ℕ} (lo : 6 ≤ k) (hi : k ≤ ${last}) :
    Good3 k (k+1) ∧ FirstThree (k*(k+1)+1) (k+1) k := by
  refine ⟨(witnesses lo hi).1,(interval lo hi (Nat.succ_pos k) (le_refl _)).mpr ?_⟩
  have eq : (k^2+1)*(k+1) = (k*(k+1)+1)*k + 1 := by ring
  exact lt_of_lt_of_eq (Nat.lt_succ_self _) eq.symm
end Threshold
`;
writeFileSync('Boxes.lean',s);



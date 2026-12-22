"""Optional discovery script. It writes no files and does not change any certificates."""
from argparse import ArgumentParser
from itertools import product
import json
import subprocess
from verify import formula, verify_words

def search(k, solver, corners, conflicts):
    if k < 3:
        raise ValueError('The orientation test assumes k >= 3')
    v, clauses = formula(k)
    cells = list(product(range(k), repeat=3))
    def threshold(index, axis, j):
        return 1+(3*index+axis)*k+j
    if corners:
        # Optional heuristic used in the searches for k=9,11.
        # An UNSAT answer with these extra clauses would prove nothing about general boxes.
        for r in product((0,k-1), repeat=3):
            idx = cells.index(r)
            for i in range(3):
                a,b,c = r[i],r[(i+1)%3],r[(i+2)%3]
                if (a == b and a != c) or (a == b == c and i == 2):
                    clauses.append([threshold(idx,i,k) if a else -threshold(idx,i,1)])
                clauses.append([threshold(idx,i,k-1) if b else -threshold(idx,i,2)])
    header = f'p cnf {v} {len(clauses)-1}\n'
    dimacs = header+''.join(' '.join(map(str,c))+' 0\n' for c in clauses[1:])
    cmd = [solver,'-q']
    if conflicts:
        cmd.extend(['-c',str(conflicts)])
    result = subprocess.run(cmd, input=dimacs.encode('ascii'), stdout=subprocess.PIPE)
    if result.returncode != 10:
        msg = 'UNSAT' if result.returncode == 20 else 'no model returned'
        print(msg, '(corner restrictions enabled)' if corners else '(unrestricted)')
        return
    true = {int(lit) for line in result.stdout.decode().splitlines() if line.startswith('v ')
            for lit in line.split()[1:]}
    rows = [1+r[i]+k*sum(threshold(t,i,j) in true for j in range(1,k+1))
            for t,r in enumerate(cells) for i in range(3)]
    verify_words(k,rows)
    print(json.dumps({str(k):rows}))

if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('k',type=int)
    p.add_argument('--solver',default='cadical')
    p.add_argument('--corners', action='store_true')
    p.add_argument('--conflicts',type=int)
    a = p.parse_args()
    search(a.k,a.solver,a.corners,a.conflicts)


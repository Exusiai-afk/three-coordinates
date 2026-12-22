"""Generate the inputs for the Lean checker. It validates every clause semantically."""
from verify import HERE, formula
import gzip

def labels(k):
    from itertools import product
    rows = list(product(range(k), repeat=3))
    zero = (0,0,0)
    variables = [zero + zero + (0,999)]
    for a in rows:
        for i in range(3):
            variables.extend(a+a+(i,j) for j in range(1,k+1))
    for a in rows:
        for ds in product((-1,0,1), repeat=3):
            b = tuple((x+y)%k for x,y in zip(a,ds))
            if a >= b or sum(map(abs,ds)) == 1:
                continue
            for i, d in enumerate(ds):
                if d:
                    variables.append(a+b+(i,0))
    return variables

def emit(k):
    v, clauses = formula(k)
    desc = labels(k)
    if len(desc) != v:
        raise ValueError('bad labels')
    for key, data in [('vars',desc),('clauses',None)]:
        with (HERE / f'{key}{k}.txt').open('w', encoding='ascii', newline='\n') as f:
            if data:
                for d in data:
                    print(*d,file=f)
            else:
                for clause in clauses[1:]:
                    points = sorted({d[i:i+3] for lit in clause for d in [desc[abs(lit)-1]] for i in (0,3)})
                    if not 1 <= len(points) <= 2:
                        raise ValueError('bad endpoints')
                    print(*points[0],*points[-1],*(2*(abs(a)-1)+int(a>0) for a in clause),file=f)
    with gzip.open(HERE / f'proof{k}.lrat.gz','rb') as f:
        (HERE / f'proof{k}.lrat').write_bytes(f.read().replace(b'\r',b''))
if __name__ == '__main__':
    for k in (3,4,5):
        emit(k)


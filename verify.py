"""Stand-alone verification for the compressed certificates. Python 3.10+."""
import gzip
import json
import sys
from itertools import product, combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(test, message):
    if not test:
        raise ValueError(message)


def verify_words(k, flat):
    """Check all unordered pairs on the torus, with no neighbour pruning."""
    n = k + 1
    p = k * n + 1
    require(len(flat) == 3 * k**3, 'wrong length')
    require(all(type(x) is int and 1 <= x <= k*n for x in flat), 'outside box')
    words = list(zip(flat[::3], flat[1::3], flat[2::3]))
    require(len({tuple(x % k for x in w) for w in words}) == k**3, 'duplicate class')
    require(all(any(x in (1, k*n) or x % k >= 2 for x in w) for w in words), 'interior point')
    images = [tuple((-n*x) % p for x in w) for w in words] + [(0, 0, 0)]
    count = 0
    for a, b in combinations(images, 2):
        require(any(n <= abs(u-v) <= p-n for u, v in zip(a, b)), 'confusable pair')
        count += 1
    # A second check in the original coordinates visits only close residue classes.
    by_res = {tuple(x % k for x in w): w for w in words}
    for r, a in by_res.items():
        for step in product((-1, 0, 1), repeat=3):
            s = tuple((x+y) % k for x, y in zip(r, step))
            if s > r:
                require(any(t == 1 or t % k >= 2 for t in
                            [abs(u-v) for u, v in zip(a, by_res[s])]), 'unrelated rows')
    print(f'k={k}    {len(images):4} words    {count:7} pairs    E({p}/{n})    PASS')


def formula(k):
    """CNF for Good3(k,k+1). The residue representative is indexed from 0.
    Literal 1 is true. Atom h[a,i,j] means height of cell (a,i) is at least j.
    A witness for a pair enforces just the one inequality it certifies.
    """
    clauses = [None, [1]]  # proof clause IDs start at 1
    v = 1

    def add(*cl):
        if 1 not in cl:
            clauses.append([x for x in cl if x != -1])

    cells = list(product(range(k), repeat=3))
    h = {}
    for a in cells:
        boundary = []
        for i, r in enumerate(a):
            H = [1] + list(range(v+1, v+k+1)) + [-1]
            v += k
            h[a, i] = H
            for j in range(2, k+1):
                add(-H[j], H[j-1])
            boundary.append(-H[1] if r == 0 else H[k] if r == k-1 else 1)
        add(*boundary)

    for a in cells:
        for step in product((-1, 0, 1), repeat=3):
            b = tuple((x+y) % k for x, y in zip(a, step))
            if a >= b:
                continue
            witnesses = []
            for i, change in enumerate(step):
                if change == 0:
                    continue
                if sum(map(abs, step)) == 1:
                    flag = 1
                else:
                    v += 1
                    flag = v
                witnesses.append(flag)
                s, t = (a,b) if change == 1 else (b,a)
                wrap = int(t[i] == 0)
                for j in range(1+wrap, k+1):
                    add(-flag, -h[t,i][j], h[s,i][j-wrap])
            add(*witnesses)
    return v, clauses


def proof(k):
    """Replay only positive-hint reverse unit propagation (RUP).
    Deletions can be ignored since we check logical consequence, not redundancy.
    No preprocessing, SAT solver, hash or precomputed CNF is trusted here.
    """
    v, clauses = formula(k)
    originals = len(clauses)-1
    seen = [0] * (2*v+1)   # true iff seen[lit] == current ID
    last = originals
    with gzip.open(HERE / f'proof{k}.lrat.gz', 'rt', encoding='ascii') as f:
        for line in f:
            parts = line.split()
            if parts[1] == 'd':
                continue
            row = list(map(int, parts))
            ident = row[0]
            cut = row.index(0)
            require(ident > last and row[-1] == 0 and cut < len(row)-2, 'invalid proof line')
            clause = row[1:cut]
            conflict = False
            for lit in clause:
                require(1 <= abs(lit) <= v, 'bad literal')
                if seen[lit] == ident:
                    conflict = True
                seen[-lit] = ident
            for hint in row[cut+1:-1]:
                if conflict:
                    break
                require(0 < hint < len(clauses) and clauses[hint] is not None, 'bad reference')
                unit = 0
                for lit in clauses[hint]:
                    if seen[-lit] == ident:
                        continue
                    require(seen[lit] != ident and unit == 0, 'not a unit or conflict')
                    unit = lit
                if unit == 0:
                    conflict = True
                else:
                    seen[unit] = ident
            require(conflict, f'no contradiction for {ident}')
            if not clause:
                print(f'k={k}    {v} variables    {originals} clauses    empty clause {ident}    PASS')
                return
            clauses.extend([None]*(ident-len(clauses)))
            clauses.append(clause)
            last = ident
    raise ValueError('missing empty clause')


def four(k):
    """Two applications to the two sides of B_k(k,k), then truncate."""
    n = k+1
    def split(s,j):
        return s+k*j, k*s-j
    def shrink(x):
        return x if x <= k*n else k*(n-1)+1+(x-1)%k
    rows = []
    for s,j,b,c in product(range(1,k+1),range(k),range(k),range(k)):
        x,y = split(s,j)
        rows.append(tuple(map(shrink, split(x,b)+split(y,c))))
    require(len(rows) == k**4, 'wrong size')
    for a in rows:
        require(all(1 <= x <= k*n for x in a), 'out of bounds')
        require(any(x in (1,k*n) or x%k >= 2 for x in a), 'missing boundary')
    for a,b in combinations(rows,2):
        require(any(d == 1 or d % k >= 2 for d in [abs(x-y) for x,y in zip(a,b)]), 'invalid 4D')
    print(f'k={k}    {len(rows)} rows in dimension 4    PASS')


if __name__ == '__main__':
    data = json.loads((HERE / 'boxes.json').read_text())
    require(list(map(int,data)) == list(range(6,12)), 'wrong parameter list')
    for K, cert in data.items():
        verify_words(int(K), cert)
    for K in (3,4,5):
        four(K)
        if '--positive-only' not in sys.argv:
            proof(K)


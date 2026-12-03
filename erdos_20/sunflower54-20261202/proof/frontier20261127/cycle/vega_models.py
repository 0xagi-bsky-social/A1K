"""List every 56-vertex Vega blow-up with all degrees 19 or 20 using rational inversion."""
import json
from fractions import Fraction
from itertools import product
from pathlib import Path


def graph(i, mu, nu):
    core = 3 * i - 1
    vertices = list(range(core)) + list('abcuvwxy')
    edges = [(x, (x + j) % core) for x in range(core) for j in range(i, 2 * i)]
    edges.extend(zip('avcubw', 'vcubwa'))
    edges.extend((x, c) for x in range(core) for c in ('au' if x < i else 'bv' if x < 2*i else 'cw'))
    edges.extend([(x, 'x') for x in 'abc'] + [(x, 'y') for x in 'uvw'] + [('x', 'y')])
    if mu: vertices.remove('y')
    if nu: vertices.remove(2*i-1)
    adj = [[0] * len(vertices) for _ in vertices]
    for x, y in edges:
        if x in vertices and y in vertices:
            u, v = vertices.index(x), vertices.index(y)
            adj[u][v] = adj[v][u] = 1
    return adj


def inverse(matrix):
    n = len(matrix)
    rows = [[Fraction(a) for a in row] + [int(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for j in range(n):
        i = next(i for i in range(j,n) if rows[i][j])
        rows[i], rows[j] = rows[j], rows[i]
        den = rows[j][j]
        rows[j] = [v/den for v in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                a = rows[i][j]
                rows[i] = [x - a*y for x,y in zip(rows[i],rows[j])]
    return [r[n:] for r in rows]


def models(i, mu, nu):
    k = 9*i-6-mu-nu
    adj = graph(i,mu,nu)
    inv = inverse(adj)
    scaled = [[x*k for x in row] for row in inv]
    assert all(x.denominator == 1 for row in scaled for x in row)
    scaled = [[int(x) for x in row] for row in scaled]
    omega = list(map(sum,scaled))
    assert min(omega)>0 and sum(omega)==3*k-1
    for j,row in enumerate(adj):
        assert sum(a*b for a,b in zip(row,omega))==k
        assert [sum(a*b for a,b in zip(row,col)) for col in zip(*scaled)] == [k*int(j==v) for v in range(len(adj))]
    out = []
    for extra in product(range(2),repeat=len(adj)):
        if sum(a*b for a,b in zip(extra,omega)) != 19-k:continue
        nums = [19*w+sum(a*b for a,b in zip(row,extra)) for w,row in zip(omega,scaled)]
        if any(x%k or x<=0 for x in nums):continue
        sizes = [x//k for x in nums]
        assert sum(sizes)==56
        assert [sum(x*y for x,y in zip(row,sizes)) for row in adj] == [19+x for x in extra]
        out.append(sizes)
    return adj,out


if __name__=='__main__':
    allmodels=[]
    for i in (2,3):
        for mu,nu in product(range(2),repeat=2):
            if 9*i-6-mu-nu>19:continue
            adj,rows = models(i,mu,nu)
            print(i,mu,nu,'classes',len(adj),'integer models',len(rows),flush=True)
            allmodels.append([i,mu,nu,adj,rows])
    Path(__file__).with_name('vega_models.json').write_text(json.dumps(allmodels,separators=(',',':'))+'\n')

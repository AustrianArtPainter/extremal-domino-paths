"""Explore alternating paths joining the odd pieces of a normalized cover."""

from collections import Counter
from datetime import datetime, timezone
from functools import lru_cache
import sys


def now():
    return datetime.now(timezone.utc).isoformat()


class Box:
    def __init__(self, m, n):
        assert m >= 2 and n >= 2
        self.m, self.n = m, n
        self.cells = range(m*n)
        self.adj = [[] for _ in self.cells]
        self.bits = {}
        self.gaps = {}
        self.paths = [[] for _ in self.cells]
        self.tile_options = [[] for _ in self.cells]
        self.vertex_data = []
        w = m + 1
        self.N = (m+1)*(n+1)
        for y in range(n+1):
            for x in range(m+1):
                v = y*w+x
                if not v:
                    continue
                i = y*m+x
                a = b = 0
                if x and 0 < y < n:
                    a = self.add(i-1-m, i-1, v-1, v)
                if y and 0 < x < m:
                    b = self.add(i-1-m, i-m, v-w, v)
                if x == m and y == 1:
                    b = self.add(m-1, m-1, v-w, v)
                if x == 1 and y == n:
                    a = self.add(m*(n-1), m*(n-1), v-1, v)
                self.vertex_data.append((v, v-1 if x else self.N, a,
                                         v-w if y else self.N, b))
        for i in self.cells:
            for j in self.adj[i]:
                if j < i:
                    continue
                self.tile_options[i].append((1<<i | 1<<j, self.bits[i,j]))
                if j == i:
                    continue
                for k in self.adj[j]:
                    if k > j:
                        self.tile_options[i].append((1<<i | 1<<j | 1<<k,
                                                     self.bits[i,j] | self.bits[j,k]))

    def add(self, i, j, a, b):
        bit = 1 << len(self.gaps)
        self.bits[i,j] = self.bits[j,i] = bit
        self.gaps[bit] = (i, j, a, b)
        self.adj[i].append(j)
        if i != j:
            self.adj[j].append(i)
        return bit

    def covers(self, mask=0, out=0):
        if mask+1 == 1 << len(self.cells):
            yield out
            return
        i = ((mask+1) & ~mask).bit_length()-1
        for tile, gaps in self.tile_options[i]:
            if not mask & tile:
                yield from self.covers(mask | tile, out | gaps)

    def adjacent(self, gaps):
        a = [[] for _ in self.cells]
        while gaps:
            d = gaps & -gaps
            i,j,*_ = self.gaps[d]
            a[i].append(j)
            if i != j:
                a[j].append(i)
            gaps ^= d
        return a

    def parts(self, gaps):
        a = self.adjacent(gaps)
        singles, odd, mate = [], [], {}
        for i in self.cells:
            if a[i] == [i]:
                singles.append(i)
                odd.append((i,(i,)))
            elif len(a[i]) == 2:
                odd.append((i,tuple(a[i])))
            elif len(a[a[i][0]]) == 1:
                mate[i] = a[i][0]
        return mate, odd

    def grid(self, gaps):
        a = self.adjacent(gaps)
        letters = {1:'>', -1:'<', self.m:'^', -self.m:'v', 0:'o'}
        return '/'.join(''.join(letters[z[0]-i] if len(z:=a[i])==1 else '*'
                                for i in range(y*self.m, (y+1)*self.m))
                        for y in reversed(range(self.n)))

    def vectors(self, gaps):
        p = [0]*(self.N+1)
        q = [0]*(self.N+1)
        p[0] = q[self.N-1] = 1
        for i, j, e, k, f in self.vertex_data:
            p[i] = (0 if gaps&e else p[j]) + (0 if gaps&f else p[k])
        for i, j, e, k, f in reversed(self.vertex_data):
            if not gaps & e:
                q[j] += q[i]
            if not gaps & f:
                q[k] += q[i]
        return p,q

    @lru_cache(maxsize=200000)
    def count(self, gaps):
        p = [0]*(self.N+1)
        p[0] = 1
        for i, j, e, k, f in self.vertex_data:
            p[i] = (0 if gaps&e else p[j]) + (0 if gaps&f else p[k])
        return p[-2]

    def moves(self, gaps, dirs=None):
        mate, odd = self.parts(gaps)
        def dfs(i, right, used, toggle, path):
            for j in self.adj[i]:
                if i == j or j in used or (dirs and j-i not in dirs):
                    continue
                bit = self.bits[i,j]
                if j in right:
                    root = right[j]
                    if dirs and root != j and root-j not in dirs:
                        continue
                    toggle_ = toggle ^ bit ^ self.bits[j,root]
                    if path[0] < root or dirs:
                        yield gaps ^ toggle_, path+(j,root)
                if j in mate:
                    k = mate[j]
                    if dirs and k-j not in dirs:
                        continue
                    yield from dfs(k, right, used | {j,k}, toggle ^ bit ^ self.bits[j,k],
                                   path+(j,k))
        for root, starts in odd:
            right = {j:c for c,ends in odd for j in ends if c != root}
            for i in starts:
                if dirs and i != root and i-root not in dirs:
                    continue
                yield from dfs(i, right, {i}, self.bits[root,i], (root,i))

    def attempt(self, gaps, dirs):
        old = self.count(gaps)
        best = None
        for mask, path in self.moves(gaps, dirs):
            new = self.count(mask)
            if best is None or best[0]<new:
                best = (new, mask, path)
            if new >= old:
                return best
        return best


def run(m, n):
    box = Box(m,n)
    stats = Counter()
    records = {}
    for g in box.covers():
        stats['all'] += 1
        v = box.count(g)
        if g.bit_count() == m*n//2:
            stats['domino'] += 1
            key = 'dimer'
        else:
            key = 'odd'
            for tag, dirs in (('seam', (1,-m)), ('turn', (1,m)), ('any', None)):
                z = box.attempt(g, dirs)
                if z and z[0] >= v:
                    stats[tag] += 1
                    break
            else:
                key = 'locked' if z else 'nopath'
                stats[key] += 1
        if key not in records or v > records[key][0]:
            records[key] = (v, g, box.grid(g))
    print(now(), (m,n), dict(stats), records, flush=True)
    box.count.cache_clear()


if __name__ == '__main__':
    print(now(), 'start', sys.argv[1:], flush=True)
    for arg in sys.argv[1:]:
        run(*map(int,arg.split('x')))
